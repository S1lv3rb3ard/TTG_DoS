# Production DoS (Fig. 5.5) and N-error (Fig. 5.4): the moiré-cell DoS (4.39) of angle set `set` at window radius W,
# scattering radius L and N* grid points per side, P = round(4/(s ε)), ε = 4.3 meV (Gaussian kernel, P s ε = 4),
# s = 0.95/B_H with B_H from W. Refit (6, 7), ComplexF32, entries ≤ 1e-5 eV dropped.
#
#   julia --project=env --threads=8 scripts/dos_production.jl <set> <W> <L> <N*> [wait]
#
# With `wait` the run starts when errors.log ends with "all done" (the GPU is shared). Writes
# runs/dos_set<set>_W<W>_L<L>_N<N*>_P<P>/ (resumable), and from it, for every divisor N of N* (nested grids):
# runs/dosN_set<set>_N<N>.f64 (the DoS on E = range(−0.2, 0.2, 4001), Float64) and runs/dosN_set<set>.txt with the
# relative N-error max_Σ |D_N − D_N*| / max_Σ |D_N*| for Σ = [−0.2, 0.2] and [−0.1, 0.1] eV.
using UnrelaxedTTG, CUDA, Printf, LinearAlgebra, SparseArrays
const here = dirname(@__DIR__)
include(joinpath(here, "examples", "moire_dos_gpu.jl"))

const set, W, L, Nstar = parse(Int, ARGS[1]), parse(Float64, ARGS[2]), parse(Float64, ARGS[3]), parse(Int, ARGS[4])
const ε = 0.0043
const E = range(-0.2, 0.2; length = 4001)
const runs = mkpath(joinpath(here, "runs"))            # dir * ".log" below is written into runs before the run creates it
logio = open(joinpath(here, "dos_production.log"), "a")
say(x...) = (println(logio, x...); flush(logio))
if length(ARGS) ≥ 5 && ARGS[5] == "wait"
    say("set ", set, ": waiting for errors.jl ", time())
    while !(isfile(joinpath(here, "errors.log")) && occursin("all done", read(joinpath(here, "errors.log"), String)))
        sleep(60)
    end
end
θ = triple_parameters(set)[1]
stack = Stack(1.42 * √3, θ)
model = Model(stack; τ = 8.5, δ = 6.5)
B_H = spectral_bound(model, W)[1]
s = 0.95 / B_H
P = round(Int, 4 / (s * ε))
dir = joinpath(runs, @sprintf("dos_set%d_W%.2f_L%.3f_N%d_P%d", set, W, L, Nstar, P))
say("=== DoS set ", set, ", θ = ", θ, ", W = ", W, ", L = ", L, ", N* = ", Nstar, ", B_H = ", B_H, ", s = ", s, ", P = ", P, ", ", time())
t = @elapsed open(dir * ".log", "a") do io
    moire_dos_gpu(; set, W, L, N = Nstar, P, directory = dir, B_H, precision = ComplexF32, drop = 1e-5, builders = 6, log = io)
end
say(@sprintf("set %d: moments done in %.0f s", set, t))

"""Summed moments of the subgrid with N points per side (N divides N*)."""
function subgrid_moments(N)
    ν = 1 / (6 * stack.Γ)
    μ = zeros(P)
    for (g, (j, _)) in enumerate(DOS_GROUPS)
        M, _ = moire_cell(stack, j)
        w = ν * abs(det(M)) / N^2
        for n₂ in 0:(Nstar ÷ N):Nstar-1, n₁ in 0:(Nstar ÷ N):Nstar-1
            μ .+= w .* read!(joinpath(dir, @sprintf("mu_g%d_n%04d.bin", g, 1 + n₁ + Nstar * n₂)), Vector{Float64}(undef, P))
        end
    end
    return μ
end
rel(F, R, mask) = maximum(abs, (F .- R)[mask]) / maximum(abs, R[mask])
inner = abs.(E) .≤ 0.1 + 1e-12
full = trues(length(E))
Ns = [N for N in 1:Nstar if Nstar % N == 0]
D = Dict(N => kpm_density(subgrid_moments(N), s, E; kernel = Gaussian(ε)) for N in Ns)
open(joinpath(runs, "dosN_set$set.txt"), "w") do io
    @printf(io, "# set %d, W %.4f, L %.3f, N* %d, P %d, s %.8g, eps %.4g eV, B_H %.6g eV\n", set, W, L, Nstar, P, s, ε, B_H)
    println(io, "# N  N-error_on_[-0.2,0.2]  on_[-0.1,0.1]  max_DoS")
    for N in Ns
        write(joinpath(runs, @sprintf("dosN_set%d_N%d.f64", set, N)), D[N])
        @printf(io, "%d %.3e %.3e %.5f\n", N, rel(D[N], D[Nstar], full), rel(D[N], D[Nstar], inner), maximum(D[N]))
    end
end
say("set ", set, ": DoS and N-errors written ", time())
