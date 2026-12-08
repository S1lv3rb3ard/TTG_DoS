# Momentum LDoS (4.36) from the moments written by `production_linecut.jl` or `production_linecut_gpu.jl`.
#
#   julia --project=. examples/ldos_from_moments.jl <directory> <output file> [P′] [Emax] [number of energies] [gauss=<ε>] [eta=<η>] [m=<order>] [jackson]
#
# The moments are evaluated with the Gaussian δ_ε of the manuscript expanded in Chebyshev polynomials, with ε = 4/(sP′) unless
# `gauss=<ε>` (eV) is given (the figures of the manuscript use `gauss=`). With `eta=<η>` (eV) the same
# moments are evaluated with the delta-Chebyshev kernel of order m (default 6) of arXiv:2512.03149,
# with `jackson` with the Jackson kernel of the arXiv version; except for `jackson` the header also gives the largest value over the energies of `truncation_bound` (1/eV, for the
# LDoS, i.e. for μ₀/6 = 1), the bound for the terms beyond P′ that are left out.
#
# Output: header lines (energies; ticks, P′ and kernel; the run parameters of meta.txt), then one line per finished momentum: index, arc length, LDoS at every energy (1/eV).

using UnrelaxedTTG, Printf
include(joinpath(@__DIR__, "kernel_argument.jl"))

kernel = kernel_argument!(ARGS)
directory, output = ARGS[1], ARGS[2]
meta = Dict(split(line, ' '; limit = 2)[1] => split(line, ' '; limit = 2)[2] for line in eachline(joinpath(directory, "meta.txt")))
P = parse(Int, meta["P"]); s = parse(Float64, meta["s"])
P′ = length(ARGS) ≥ 3 ? parse(Int, ARGS[3]) : P
1 ≤ P′ ≤ P || throw(ArgumentError("P′ = $P′ must lie in 1, …, P = $P (the number of stored moments)"))
Emax = length(ARGS) ≥ 4 ? parse(Float64, ARGS[4]) : 0.25
E = range(-Emax, Emax; length = length(ARGS) ≥ 5 ? parse(Int, ARGS[5]) : 1001)
kernel = something(kernel, default_kernel(s, P′))             # no kernel argument: Gaussian δ_ε with ε = 4/(sP′)
arclength = parse.(Float64, split(meta["arclength"]))
open(output, "w") do io
    println(io, "# E (eV): ", join(E, " "))
    println(io, "# ticks: ", meta["ticks"], " P ", P′, " resolution_eV ", kpm_resolution(s, P′, kernel),
        kernel isa DeltaChebyshev ? " kernel delta-Chebyshev m $(length(kernel.z)) truncation_bound_per_eV $(maximum(truncation_bound(kernel, s, E, P′)))" :
        kernel isa Gaussian ? " kernel Gaussian truncation_bound_per_eV $(maximum(truncation_bound(kernel, s, E, P′)))" : "")
    println(io, "# run: ", join(("$k $(meta[k])" for k in ("theta", "W", "L", "Nq", "B_H", "s", "interlayer", "varsigma", "precision", "drop_eV") if haskey(meta, k)), "; "),
        haskey(meta, "interlayer") ? "" : "; interlayer fang_kaxiras (no interlayer line in meta.txt)")
    for i in eachindex(arclength)
        name = joinpath(directory, @sprintf("mu_%04d.bin", i))
        moments_complete(name, P) || continue                 # missing, cut off, or all zeros (not finished)
        μ = Vector{Float64}(undef, P); read!(name, μ)
        println(io, i, " ", arclength[i], " ", join(kpm_density(view(μ, 1:P′), s, E; kernel) ./ 6, " "))
    end
end
println("wrote ", output, " (", kernel_text(kernel, s, P′), ")")
