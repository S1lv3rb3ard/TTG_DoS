# Quick check of sweep_L(...; directory): the moments it stores reproduce its differences.
using UnrelaxedTTG, CUDA, Printf, LinearAlgebra, SparseArrays
const here = dirname(@__DIR__)
include(joinpath(here, "examples", "choose_W.jl"))
d = joinpath(here, "runs", "test_sweep_L_directory")
rm(d; recursive = true, force = true)
E = range(-0.2, 0.2; length = 4001)
model = Model(Stack(1.42 * √3, triple_parameters(1)[1]); τ = 8.5, δ = 6.5)
B_H = spectral_bound(model, 0.3)[1]; s = 0.95 / B_H
kernel = Gaussian(4 / (s * 300))
r = sweep_L(; set = 1, W = 0.3, Ls = (10.0, 15.0), L_ref = 20.0, P = 300, B_H, momenta = 1:150:301, directory = d, kernel, E)
load(L, i) = read!(joinpath(d, @sprintf("mu_L%.6f_q%04d.bin", L, i)), Vector{Float64}(undef, 300))
for (c, i) in enumerate(r.momenta), (row, L) in enumerate(r.Ls)
    η = relative_difference(kpm_density(load(L, i), s, E; kernel), kpm_density(load(20.0, i), s, E; kernel))
    @printf("q %d L %.1f: sweep_L %.6e, from stored moments %.6e\n", i, L, r.difference[row, c], η)
end
println(readdir(d))
