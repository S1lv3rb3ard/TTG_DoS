# GPU moiré-cell DoS driver against the CPU rule `moire_dos` (same W, L, N, P, B_H).
#   julia --project=env --threads=8 scripts/check_dos_gpu.jl
using UnrelaxedTTG, CUDA, Printf, LinearAlgebra
const here = dirname(@__DIR__)
include(joinpath(here, "examples", "moire_dos_gpu.jl"))

W, L, N, P = 0.30, 20.0, 2, 256
stack = Stack(1.42 * √3, (-1.4, 0.0, 2.8))
model = Model(stack; τ = 8.5, δ = 6.5)
B_H = spectral_bound(model, W)[1]
E = range(-0.2, 0.2; length = 401)
t = @elapsed cpu = moire_dos(model, E; W, L, N, P, B_H)
@printf("CPU: %.1f s, %d centres, %d missing, mass %.6f\n", t, sum(cpu.centres), sum(cpu.missing), cpu.mass)
dir = joinpath(here, "check_dos_gpu")
isdir(dir) && rm(dir; recursive = true)
t = @elapsed moire_dos_gpu(; set = 1, W, L, N, P, directory = dir, B_H, builders = 4)
gpu = moire_dos_from_directory(dir; E)
@printf("GPU: %.1f s; max |μ_GPU − μ_CPU| / μ₀ = %.2e; max |ρ_GPU − ρ_CPU| / max ρ = %.2e\n", t,
    maximum(abs, gpu.μ .- cpu.μ) / cpu.μ[1], maximum(abs, gpu.ρ .- cpu.ρ) / maximum(cpu.ρ))
