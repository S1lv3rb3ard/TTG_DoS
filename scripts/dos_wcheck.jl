# DoS W-check: the moiré-cell DoS (4.39) of angle set `set` at N for several W at the same L,
# the same scale s = 0.95/B_H (B_H from the largest W, the reference) and P = round(4/(s ε)), ε = 4.3 meV (Gaussian
# kernel, P s ε = 4). Refit (6, 7), ComplexF32, entries ≤ 1e-5 eV dropped.
#
#   julia --project=env --threads=6 scripts/dos_wcheck.jl <set> <L> <N> <W> <W> ...      (default: 1 47.375 6 0.25 0.30 0.40)
#
# Writes runs/dos_set<set>_W<W>_L<L>_N<N>_P<P>/ (moments per grid point, resumable) and runs/dos_wcheck_set<set>.txt:
# the relative difference max_Σ |D_W − D_ref| / max_Σ |D_ref| for Σ = [−0.2, 0.2] and [−0.1, 0.1] eV, at N and on the
# subgrids M | N, and the N-difference to N at each W; and dos_wcheck_set<set>_W<W>.f64
# (the DoS at N on E = range(−0.2, 0.2, 4001), Float64).
using UnrelaxedTTG, CUDA, Printf, LinearAlgebra, SparseArrays
const here = dirname(@__DIR__)
include(joinpath(here, "examples", "moire_dos_gpu.jl"))

const set, L, N = isempty(ARGS) ? (1, 47.375, 6) : (parse(Int, ARGS[1]), parse(Float64, ARGS[2]), parse(Int, ARGS[3]))
const Ws = Tuple(sort(isempty(ARGS) ? [0.25, 0.30, 0.40] : parse.(Float64, ARGS[4:end]); rev = true))
const ε = 0.0043
const subgrids = [M for M in 2:N if N % M == 0]
const E = range(-0.2, 0.2; length = 4001)
const runs = joinpath(here, "runs")
θ = triple_parameters(set)[1]
stack = Stack(1.42 * √3, θ)
model = Model(stack; τ = 8.5, δ = 6.5)
B_H = spectral_bound(model, maximum(Ws))[1]
s = 0.95 / B_H
P = round(Int, 4 / (s * ε))
logio = open(joinpath(here, "dos_wcheck.log"), "a")
say(x...) = (println(logio, x...); flush(logio))
say("=== DoS W-check set ", set, ", θ = ", θ, ", L = ", L, ", N = ", N, ", B_H = ", B_H, ", s = ", s, ", P = ", P, ", ", time())

dirs = Dict(W => joinpath(runs, @sprintf("dos_set%d_W%.2f_L%.3f_N%d_P%d", set, W, L, N, P)) for W in Ws)
for W in sort(collect(Ws))                      # the cheap ones first
    t = @elapsed open(dirs[W] * ".log", "a") do io
        moire_dos_gpu(; set, W, L, N, P, directory = dirs[W], B_H, precision = ComplexF32, drop = 1e-5,
            builders = 4, log = io)
    end
    say(@sprintf("W = %.2f done in %.0f s", W, t))
end

"""Summed moments of the subgrid with M points per side (M divides N): μ = ∑_g ν |det M_j| / M² ∑_{n ∈ (N/M) {0,…,M−1}²} μ_{g,n}."""
function subgrid_moments(dir, M)
    N % M == 0 || throw(ArgumentError("$M does not divide $N"))
    ν = 1 / (6 * stack.Γ)
    μ = zeros(P)
    for (g, (j, _)) in enumerate(DOS_GROUPS)
        Mⱼ, _ = moire_cell(stack, j)
        w = ν * abs(det(Mⱼ)) / M^2
        for n₂ in 0:(N ÷ M):N-1, n₁ in 0:(N ÷ M):N-1
            μ .+= w .* read!(joinpath(dir, @sprintf("mu_g%d_n%04d.bin", g, 1 + n₁ + N * n₂)), Vector{Float64}(undef, P))
        end
    end
    return μ
end
D(W, M) = kpm_density(subgrid_moments(dirs[W], M), s, E; kernel = Gaussian(ε))
rel(F, R, mask) = maximum(abs, (F .- R)[mask]) / maximum(abs, R[mask])
inner = abs.(E) .≤ 0.1 .+ 1e-12
full = trues(length(E))
open(joinpath(runs, "dos_wcheck_set$set.txt"), "w") do io
    @printf(io, "# set %d, L %.3f, N %d, P %d, s %.8g, eps %.4g eV, B_H %.6g eV\n", set, L, N, P, s, ε, B_H)
    println(io, "# W M  W-difference_to_W$(maximum(Ws))_on_[-0.2,0.2]  on_[-0.1,0.1]  N-difference_to_N$(N)_on_[-0.2,0.2]  on_[-0.1,0.1]  max_DoS")
    ref = Dict(M => D(maximum(Ws), M) for M in subgrids)
    for W in Ws
        D6 = D(W, N)
        write(joinpath(runs, @sprintf("dos_wcheck_set%d_W%.2f.f64", set, W)), D6)
        for M in subgrids
            DM = M == N ? D6 : D(W, M)
            @printf(io, "%.2f %d %.3e %.3e %.3e %.3e %.4f\n", W, M, rel(DM, ref[M], full), rel(DM, ref[M], inner),
                rel(DM, D6, full), rel(DM, D6, inner), maximum(DM))
        end
    end
end
say("results written ", time())
