# P-convergence at fixed ε: the relative error (3.7) of δ_ε^P against δ_ε^{P_max} (same moments, same ε) as a function of
# P s ε ≤ 8, for ε = 4/(s P_max) · 2^k, k = 1, 2, 3 (so that P_max s ε = 8, 16, 32), from the stored moments of
#   (a) the tight-binding line cut of θ = (−1.4°, 0°, 2.8°) (the run with Nq = 60; 31 momenta 1:10:301, P_max = 9290), and
#   (b) the DoS of θ = (−1.4°, 0°, 2.8°) at N = 24 (P_max = 3472; moments summed with the weights of (4.39)).
# Next to the error it writes the bound (2.82) of Lemma 2.6, b(P) = 20/(π P s ε²) exp(−P²s²ε²/2), in the normalization of
# the error: |D_P − D_{P_max}| ≤ m (b(P) + b(P_max)), where m is the total weight of the diagonal entries (μ₀/6 for the
# momentum LDoS, μ₀ for the DoS), so the error relative to r = max_Σ |D_{P_max}| is at most m (b(P) + b(P_max))/r, and the
# column is the largest of these over the momenta. The bound is written only where (2.82) applies, P s ε ≥ 1 (NaN otherwise);
# since the tail decreases with P, b(P) is evaluated at min(P, ⌊(sε)^{-3/2}⌋), where P²s³ε³ ≤ 1 holds. The last column is
# the sharper bound `truncation_bound` of the code in the same normalization.
#     julia --project=env --threads=12 scripts/p_convergence.jl
# Output: runs/pconv_linecut_set1.txt, runs/pconv_dos_set1.txt
# (columns: eps_eV P Pseps worst_error median_error bound_2.82 code_bound).
using UnrelaxedTTG, Printf, LinearAlgebra, Statistics
const here = dirname(@__DIR__)
const runs = joinpath(here, "runs")
const E = range(-0.2, 0.2; length = 4001)
meta(dir) = Dict(first(split(l, ' '; limit = 2)) => last(split(l, ' '; limit = 2)) for l in eachline(joinpath(dir, "meta.txt")) if occursin(' ', l))
rel(F, R) = maximum(abs, F .- R) / maximum(abs, R)

"""Bound (2.82) of Lemma 2.6 on ∑_{n≥P} |c_n(E)| for |sE| ≤ 1/2; NaN for P s ε < 1. For P²s³ε³ > 1 it is evaluated at
the largest P′ < P with P′²s³ε³ ≤ 1, which bounds the tail at P since the tail decreases with P."""
function bound281(s, ε, P)
    P * s * ε ≥ 1 || return NaN
    P′ = min(P, floor(Int, (s * ε)^(-3 / 2)))
    return 20 / (π * P′ * s * ε^2) * exp(-(P′ * s * ε)^2 / 2)
end

"""Rows (ε, P, P s ε, worst, median, bound (2.82), code bound) over the moment vectors μs (each of length P_max),
F = kpm_density(μ, s, E)/scale. For each moment vector, the error relative to r = max_Σ |reference| is at most
(μ₀/scale)(b(P) + b(P_max))/r; the bound columns are the largest of these over the moment vectors."""
function pconv(μs, s, Pmax; scale = 1.0)
    rows = []
    maximum(abs, s .* E) ≤ 1 / 2 || error("the hypothesis |sE| ≤ 1/2 of (2.82) fails on Σ")
    for k in 1:3
        ε = 2^k * 4 / (s * Pmax)
        kernel = Gaussian(ε)
        R = [kpm_density(μ, s, E; kernel) ./ scale for μ in μs]
        weight = [abs(μ[1]) / scale / maximum(abs, r) for (μ, r) in zip(μs, R)]      # m / r per moment vector
        codemax = maximum(truncation_bound(kernel, s, E, Pmax))
        for x in 0.5:0.25:min(8.0, Pmax * s * ε - 0.25)
            P = round(Int, x / (s * ε))
            η = zeros(length(μs))
            Threads.@threads for c in eachindex(μs)
                η[c] = rel(kpm_density(μs[c][1:P], s, E; kernel) ./ scale, R[c])
            end
            b = maximum(weight) * (bound281(s, ε, P) + bound281(s, ε, Pmax))
            bcode = maximum(weight) * (maximum(truncation_bound(kernel, s, E, P)) + codemax)
            push!(rows, (ε, P, P * s * ε, maximum(η), median(η), b, bcode))
        end
    end
    return rows
end
function write_rows(file, rows, note)
    open(file, "w") do io
        println(io, "# ", note)
        println(io, "# eps_eV P Pseps worst_error median_error bound_2.82 code_bound (bounds: max over the moment vectors of mu0/scale*(b(P)+b(Pmax))/max|reference|)")
        for r in rows; @printf(io, "%.6g %d %.4f %.6e %.6e %.6e %.6e\n", r...); end
    end
end

# (a) line cut
dir = only(filter(d -> startswith(d, "linecut_set1_tb_") && isdir(joinpath(runs, d)) && isfile(joinpath(runs, d, "meta.txt")) &&
    get(meta(joinpath(runs, d)), "Nq", "") == "60", readdir(runs)))
m = meta(joinpath(runs, dir))
s, Pmax, Nq = parse(Float64, m["s"]), parse(Int, m["P"]), parse(Int, m["Nq"])
μs = [read!(joinpath(runs, dir, @sprintf("mu_%04d.bin", i)), Vector{Float64}(undef, Pmax)) for i in 1:10:(5Nq + 1)]
rows = pconv(μs, s, Pmax; scale = 6.0)
write_rows(joinpath(runs, "pconv_linecut_set1.txt"), rows, "$dir, momentum LDoS F = kpm/6, error = worst/median over $(length(μs)) momenta")
println("line cut done")

# (b) DoS at N = 24
dir = only(filter(d -> startswith(d, "dos_set1_W0.30_L47.375_N24_") && isdir(joinpath(runs, d)), readdir(runs)))
m = meta(joinpath(runs, dir))
s, Pmax, N = parse(Float64, m["s"]), parse(Int, m["P"]), parse(Int, m["N"])
θ = Tuple(parse.(Float64, split(m["theta"])))
stack = Stack(1.42 * √3, θ)
ν = 1 / (6 * stack.Γ)
μ = zeros(Pmax)
const DOS_GROUPS = [(j, valley) for j in 1:3 for valley in (1, -1)]      # as in examples/moire_dos_gpu.jl
for (g, (j, _)) in enumerate(DOS_GROUPS)
    M, _ = moire_cell(stack, j)
    for i in 1:N^2
        μ .+= (ν * abs(det(M)) / N^2) .* read!(joinpath(runs, dir, @sprintf("mu_g%d_n%04d.bin", g, i)), Vector{Float64}(undef, Pmax))
    end
end
rows = pconv([μ], s, Pmax)
write_rows(joinpath(runs, "pconv_dos_set1.txt"), rows, "$dir, DoS, error relative to the reference with all $Pmax moments; bounds scaled by mu_0 = $(μ[1])")
println("DoS done")
