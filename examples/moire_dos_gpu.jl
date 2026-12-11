# Density of states by the moiré-cell rule (4.39) with the Chebyshev recurrence on the GPU.
#
#   using CUDA; include("examples/moire_dos_gpu.jl")
#   moire_dos_gpu(; set = 1, W = 0.40, L = 73.75, N = 12, P = 4000, directory = "dos_theta1_N12")
#   result = moire_dos_from_directory("dos_theta1_N12"; E = range(-0.1, 0.1; length = 2001), kernel = Gaussian(0.0043))
#
# The rule is that of `moire_dos` (src/dos.jl, Proposition 4.10): for every layer j, valley K̃ and
# grid point r_n = M_j n/N, n ∈ {0, …, N − 1}², the window 𝒲*(K̃ + r_n, W) ∩ ℒ*(L) is built and the
# moments of the centre labels x_m with ‖r_n + M_j m‖₂ < W_j are summed. Here CPU tasks build the
# windows and matrices, one GPU task computes the moments (the start orbitals in batches of
# `batch` columns with the sliced-ELLPACK recurrence of the line cuts), and the summed moments of every
# point are written to `mu_g<group>_n<point>.bin`, so that a run can be stopped and resumed and
# the DoS can be evaluated afterwards with any kernel. `moire_dos_from_directory` adds the points
# with the weights ν*|det M_j|/N² of `moire_dos`.

using UnrelaxedTTG, CUDA, Printf, LinearAlgebra, SparseArrays
using UnrelaxedTTG: Vec2, scaled, triple, others
using StaticArrays: SVector, setindex
include(joinpath(@__DIR__, "kernel_argument.jl"))            # interlayer_meta

"""The six groups (layer j, valley) of the rule, in the order of `moire_dos`."""
const DOS_GROUPS = [(j, valley) for j in 1:3 for valley in (1, -1)]

"""
    dos_point(model, g, i, N, W, L; layer2 = 1) -> (H, start, centres, skipped, labels)

The window, matrix and start orbitals of grid point `i` (1-based, n = (n₁, n₂) with
i = 1 + n₁ + N n₂) of group `g` of `DOS_GROUPS`, as in `moire_dos`.
"""
function dos_point(model, g, i, N, W, L; layer2 = 1)
    stack = model.stack
    T = Float64
    Wⱼ, Lⱼ = triple(T, W), triple(T, L)
    j, valley = DOS_GROUPS[g]
    M, k = moire_cell(stack, j; layer2)
    K̃ = valley == 1 ? stack.K[j] : stack.K′[j]
    n = SVector((i - 1) % N, (i - 1) ÷ N)
    r = M * n / N
    window = Window(stack, K̃ + r, Wⱼ, Lⱼ)
    norm(window.K̃[j] - K̃) < 1e-9 * stack.Knorm ||
        throw(ErrorException("the nearest Dirac point of layer $j to K̃ + r_n is not K̃"))
    reach = ceil(Int, Wⱼ[j] / minimum(svdvals(Matrix(M)))) + 1
    m₀ = round.(Int, -(inv(M) * r))
    start, skipped = Int[], 0
    for d₂ in -reach:reach, d₁ in -reach:reach
        m = m₀ + SVector(d₁, d₂)
        norm(r + M * m) < Wⱼ[j] || continue
        index = get(window.index, Label(j, setindex(zero(SVector{3,SVector{2,Int}}), m, k)), 0)
        index == 0 ? (skipped += 1) : append!(start, orbitals(index))
    end
    return hamiltonian(model, window), start, length(start) ÷ 2, skipped, length(window)
end

"""
    moire_dos_gpu(; set, θ, W, L, N, P, directory, B_H, interlayer, precision, drop, batch, builders,
                  queue, log, layer2) -> directory

Moments of the moiré-cell rule (4.39) for the triple `set` (or the angles `θ`, degrees), window
radius `W` and scattering radius `L` (Å⁻¹, numbers or triples), N² grid points per moiré cell and
P moments, written to `directory`:

- `meta.txt`: theta, W, L, N, P, B_H, s, precision, drop, interlayer, layer2 (a resumed run must
  match it line by line, see `claim_directory`);
- `mu_g<g>_n<i>.bin`: the P moments of point i of group g, summed over its centre orbitals;
- `points.txt`: one line `g i centres skipped labels seconds` per finished point.

`B_H` (eV) defaults to `spectral_bound(model, W)[1]` (the window bound, as in `linecut_gpu`); the
scale is s = (1 − δ_s)/B_H, δ_s = 0.05, and every matrix is checked against ‖Ĥ‖_∞ ≤ B_H.
`precision` is the arithmetic of the recurrence (`ComplexF64` by default, `ComplexF32` faster), and
entries with |h| ≤ `drop` (eV, default 0) are removed. The matrix goes to the GPU in the sliced
ELLPACK format on the rows reachable from the start orbitals (`SlicedELL`), and the moments are
computed `batch` start orbitals at a time (default 6, the largest number for which the recurrence
kernel keeps to 64 registers in ComplexF64; the moments of each call are summed on the GPU without
a host synchronisation per step). `builders` CPU tasks assemble ahead;
`queue` matrices are held between them and the GPU. Points already in the folder are skipped.
"""
function moire_dos_gpu(; set::Int = 0, θ = nothing, W, L, N::Int, P::Int, directory::String,
        B_H = nothing, interlayer = DEFAULT_INTERLAYER, precision::Type = ComplexF64, drop::Real = 0.0,
        batch::Int = 6, builders::Int = max(1, Threads.nthreads() - 2), queue::Int = 4, log::IO = stdout,
        layer2::Int = 1)
    θ = θ === nothing ? triple_parameters(set)[1] : Tuple(Float64.(θ))
    stack = Stack(1.42 * √3, θ)
    model = Model(stack; CUTOFF..., interlayer)
    Wⱼ, Lⱼ = triple(Float64, W), triple(Float64, L)
    for j in 1:3
        M, k = moire_cell(stack, j; layer2)
        √3 * dirac_separation(stack, j, k) ≤ Wⱼ[j] || throw(ArgumentError(
            "Proposition 4.10 needs √3 β_jk ≤ W_j for layer $j: $(√3 * dirac_separation(stack, j, k)) > $(Wⱼ[j])"))
    end
    δ_s = 0.05
    B_W, _ = spectral_bound(model, Wⱼ)
    B_H = Float64(something(B_H, B_W))
    s = (1 - δ_s) / B_H
    drop = Float64(drop)
    meta = sprint() do io
        println(io, "theta ", join(θ, " ")); println(io, "W ", join(Wⱼ, " ")); println(io, "L ", join(Lⱼ, " "))
        println(io, "N ", N); println(io, "P ", P); println(io, "B_H ", B_H); println(io, "delta_s ", δ_s); println(io, "s ", s)
        println(io, "precision ", precision); println(io, "drop_eV ", drop); println(io, "tau ", CUTOFF.τ); println(io, "delta ", CUTOFF.δ)
        println(io, "layer2 ", layer2)
        interlayer_meta(io, interlayer)
    end
    claim_directory(directory, meta)
    try
        file(g, i) = joinpath(directory, @sprintf("mu_g%d_n%04d.bin", g, i))
        pending = [(g, i) for g in eachindex(DOS_GROUPS) for i in 1:N^2 if !moments_complete(file(g, i), P)]
        @printf(log, "%d of %d points to do; B_H = %.4f eV, s = %.6f /eV, %s, drop %.1e eV, batch %d\n",
            length(pending), 6N^2, B_H, s, precision, drop, batch); flush(log)
        jobs = Channel{Tuple{Int,Int}}(length(pending))
        foreach(p -> put!(jobs, p), pending); close(jobs)
        built = Channel{Any}(queue)
        points = open(joinpath(directory, "points.txt"), "a")
        workers = map(1:builders) do _
            Threads.@spawn try
                for (g, i) in jobs
                    t = time()
                    H, start, centres, skipped, labels = dos_point(model, g, i, N, Wⱼ, Lⱼ; layer2)
                    drop > 0 && droptol!(H, drop)
                    H̃ = isempty(start) ? nothing : SlicedELL(scaled(H, s, B_H), precision; reach = start)
                    put!(built, (g, i, H̃, start, centres, skipped, labels, time() - t))
                end
            catch err
                close(built, err)                          # the GPU loop below then throws instead of waiting
                rethrow()
            end
        end
        closer = Threads.@spawn (foreach(wait, workers); close(built))
        done = 0
        for (g, i, H̃, start, centres, skipped, labels, t_build) in built
            t = time()
            μ = zeros(P)
            if !isempty(start)
                G = gpu_matrix(H̃)
                for part in Iterators.partition(start, batch)
                    μ .+= chebyshev_moments(G, collect(part), P)
                end
                CUDA.unsafe_free!(G)
            end
            write_moments(file(g, i), μ)
            done += 1
            println(points, join((g, i, centres, skipped, labels, round(t_build, digits = 2), round(time() - t, digits = 2)), ' ')); flush(points)
            @printf(log, "%5d/%d  group %d point %4d: %4d centres, %d skipped, %7d labels, build %.1f s, GPU %.1f s\n",
                done, length(pending), g, i, centres, skipped, labels, t_build, time() - t); flush(log)
        end
        wait(closer)
        close(points)
    finally
        unlock_directory(directory)
    end
    return directory
end

"""
    moire_dos_from_directory(directory; E, kernel = nothing, P = nothing) -> result

The DoS of a finished `moire_dos_gpu` run: μ = ∑_g ν*|det M_j|/N² ∑_i μ_{g,i} (ν* = 1/(6|Γ*|)) and
ρ = `kpm_density(μ[1:P], s, E; kernel)`. `P` (default: all stored moments) uses only the first P
moments, the run at a coarser resolution. `kernel` (default: the Gaussian δ_ε with ε = 4/(sP),
`default_kernel(s, P)`). `result`: `E`, `ρ`, `μ`, `s`, `kernel` (the kernel used), `N`, `P`.
"""
function moire_dos_from_directory(directory::AbstractString; E, kernel = nothing, P = nothing)
    meta = Dict(first(split(l, ' '; limit = 2)) => last(split(l, ' '; limit = 2))
                for l in eachline(joinpath(directory, "meta.txt")) if occursin(' ', l))
    θ = Tuple(parse.(Float64, split(meta["theta"])))
    N, Pₛ, s = parse(Int, meta["N"]), parse(Int, meta["P"]), parse(Float64, meta["s"])
    layer2 = parse(Int, get(meta, "layer2", "1"))
    P = something(P, Pₛ)
    P ≤ Pₛ || throw(ArgumentError("the run has only $Pₛ moments"))
    stack = Stack(1.42 * √3, θ)
    ν = 1 / (6 * stack.Γ)
    μ = zeros(Pₛ)
    for (g, (j, _)) in enumerate(DOS_GROUPS)
        M, _ = moire_cell(stack, j; layer2)
        w = ν * abs(det(M)) / N^2
        for i in 1:N^2
            f = joinpath(directory, @sprintf("mu_g%d_n%04d.bin", g, i))
            isfile(f) && filesize(f) == 8Pₛ || throw(ErrorException("point $i of group $g is missing in $directory"))
            μ .+= w .* read!(f, Vector{Float64}(undef, Pₛ))
        end
    end
    kernel = something(kernel, default_kernel(s, P))
    return (E = collect(E), ρ = kpm_density(μ[1:P], s, E; kernel), μ = μ, s = s, kernel = kernel, N = N, P = P)
end
