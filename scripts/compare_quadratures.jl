# Small-case comparison of the two density-of-states quadratures (Table S1 of the supplementary material).
# Package UnrelaxedTTG.jl v0.8.0, double precision, CPU, 20 threads. Output of the run of 1 December 2026:
# compare_quadratures_output.txt
#     julia --project=env --threads=20 scripts/compare_quadratures.jl
#   brillouin_dos : T_N^W on the grid {B_j n/N : n in {0..N-1}^2}, zero-label entries
#   moire_dos     : moiré-cell rule (CPU version of moire_dos_gpu, which produced Figures 9 and 10)
using UnrelaxedTTG, LinearAlgebra, Printf
stack = Stack(1.42*sqrt(3), (-1.4, 0.0, 2.8)); model = Model(stack; τ = 8.5, δ = 6.5)
E = range(-0.2, 0.2; length = 401); W = 0.20
B_W = spectral_bound(model, (W, W, W))[1]
P = 300; s = 0.95/B_W; ε = 4/(s*P)          # P = 1200 (ε = 10.0 meV) in the first run
println("B_W = ", B_W, " s = ", s, " ε = ", ε)
const RES = Dict{Any,Any}()
function runone(kind, L, N)
    if kind === :moire
        t = @elapsed r = moire_dos(model, E; W = W, L = L, N = N, P = P, B_H = B_W, kernel = Gaussian(ε))
        RES[(kind, L, N)] = r.ρ
        @printf("moire L=%.0f N=%d: %.1f s, nodes %s, missing %s, labels %d, mass %.6f\n", L, N, t, string(r.centres), string(r.missing), r.labels, r.mass)
    else
        t = @elapsed r = brillouin_dos(model, E; W = W, L = L, N = N, P = P, B_H = B_W, kernel = Gaussian(ε))
        RES[(kind, L, N)] = r.ρ
        @printf("bz L=%.0f N=%d: %.1f s, nodes %s, mass %.6f\n", L, N, t, string(r.points), r.mass)
    end
end
# Runs carried out on 1 December 2026 (the list originally continued with L = 30 and N = 960; those runs were stopped).
for (k, L, N) in ((:moire,20.0,2), (:moire,20.0,4), (:moire,20.0,8), (:bz,20.0,120), (:bz,20.0,240), (:bz,20.0,480), (:moire,20.0,16),
                  (:moire,30.0,4))
    runone(k, L, N)
end
rel(a, b) = maximum(abs.(a .- b)) / maximum(abs.(b))       # as (3.6) of the manuscript
for (a, b) in (((:moire,20.0,2),(:moire,20.0,16)), ((:moire,20.0,4),(:moire,20.0,16)), ((:moire,20.0,8),(:moire,20.0,16)),
               ((:bz,20.0,120),(:bz,20.0,480)), ((:bz,20.0,240),(:bz,20.0,480)), ((:moire,20.0,16),(:bz,20.0,480)),
               ((:moire,20.0,8),(:bz,20.0,480)), ((:moire,20.0,4),(:bz,20.0,480)), ((:moire,20.0,2),(:bz,20.0,480)),
               ((:moire,20.0,16),(:bz,20.0,240)), ((:moire,30.0,4),(:moire,20.0,4)))
    @printf("%s vs %s: %.3e\n", string(a), string(b), rel(RES[a], RES[b]))
end
