# Momentum LDoS of finished line-cut folders with the Gaussian kernel:
#   julia --project=env scripts/ldos_from_runs.jl <ε in eV> <folder>...
# For each folder writes ldos_gauss<ε meV>.f32 (Float32, momenta × energies, column-major,
# E = range(−0.2, 0.2, 801)) and ldos_gauss<ε meV>.txt (s, P, ε, P s ε, number of momenta,
# and the truncation bound of the Chebyshev sum).
using UnrelaxedTTG, Printf

const E = range(-0.2, 0.2; length = 801)
ε = parse(Float64, ARGS[1])
for dir in ARGS[2:end]
    meta = Dict(first(split(l, ' '; limit = 2)) => last(split(l, ' '; limit = 2)) for l in eachline(joinpath(dir, "meta.txt")) if occursin(' ', l))
    s, P, Nq = parse(Float64, meta["s"]), parse(Int, meta["P"]), parse(Int, meta["Nq"])
    n = 5Nq + 1
    F = zeros(Float32, n, length(E))
    Threads.@threads for i in 1:n
        μ = read!(joinpath(dir, @sprintf("mu_%04d.bin", i)), Vector{Float64}(undef, P))
        F[i, :] .= kpm_density(μ, s, E; kernel = Gaussian(ε)) ./ 6
    end
    tag = @sprintf("gauss%.2fmeV", 1e3ε)
    write(joinpath(dir, "ldos_$tag.f32"), F)
    bound = maximum(truncation_bound(Gaussian(ε), s, E, P))
    open(joinpath(dir, "ldos_$tag.txt"), "w") do io
        @printf(io, "s %.12g\nP %d\neps %.6g\nPseps %.4f\nmomenta %d\ntruncation_bound_per_orbital %.3e\n", s, P, ε, P * s * ε, n, bound)
    end
    @printf("%s: %d momenta, P s ε = %.3f, max LDoS %.3f, truncation bound %.1e\n", dir, n, P * s * ε, maximum(F), bound)
end
