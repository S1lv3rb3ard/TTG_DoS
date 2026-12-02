# Error figure (Fig. 5.3), one angle triple:
# relative W-error (top row) and L-error (bottom row) (5.2) of the momentum LDoS at three momenta of the line cut (columns),
# for P_k = P/2^k with the Gaussian kernel of width ε_k = 4/(s P_k).
#     julia --project=<env with CairoMakie> scripts/plot_errors.jl <runs dir> <output dir> [set] [momentum indices...]
# Default: set 1, momenta 61 (K₂), 121 (Γ₁₂), 181 (Γ₂₃) of the 301 (Nq = 60).
# Input: runs/errW_set<k>.txt, runs/errL_set<k>.txt (errors.jl: columns parameter, P, ε, max, median, then one column per
# momentum 1:30:301) and the single-precision floor in runs/errW_set<k>_*/result.txt.
using CairoMakie, DelimitedFiles, Printf

runs, out = ARGS[1], ARGS[2]
set = length(ARGS) ≥ 3 ? parse(Int, ARGS[3]) : 1
picked = length(ARGS) ≥ 4 ? parse.(Int, ARGS[4:end]) : [61, 121, 181]
mkpath(out)
const momenta = collect(1:30:301)
const names = Dict(1 => "K₁", 61 => "K₂", 121 => "Γ₁₂", 181 => "Γ₂₃", 241 => "K₂", 301 => "K₃")
const titles = Dict(1 => "θ = (−1.4°, 0°, 2.8°)", 2 => "θ = (−√3/2°, 0°, √2/2°)", 5 => "θ = (−0.7°, 0°, 1.4°)")
superscript(n) = join(Dict('-' => '⁻', '0' => '⁰', '1' => '¹', '2' => '²', '3' => '³', '4' => '⁴', '5' => '⁵', '6' => '⁶', '7' => '⁷',
    '8' => '⁸', '9' => '⁹')[c] for c in string(n))
const decade_ticks = (10.0 .^ (-14:0), [k == 0 ? "1" : "10" * superscript(k) for k in -14:0])
save_both(fig, name) = (save(joinpath(out, name * ".pdf"), fig); save(joinpath(out, name * ".png"), fig, px_per_unit = 2))
function floor_of(k)
    d = filter(n -> startswith(n, "errW_set$(k)_") && isdir(joinpath(runs, n)), readdir(runs))
    isempty(d) && return nothing
    f = joinpath(runs, last(d), "result.txt")
    isfile(f) || return nothing
    return parse(Float64, split(first(filter(startswith("floor"), readlines(f))))[2])
end
label_of(i) = haskey(names, i) ? "q = $(names[i]) (index $i)" : "q index $i"

fig = Figure(size = (300 * length(picked) + 60, 620))
colors = Makie.wong_colors()
f = floor_of(set)
local ax
for (row, (name, xlabel)) in enumerate((("W", "W (Å⁻¹)"), ("L", "L (Å⁻¹)")))
    d = readdlm(joinpath(runs, "err$(name)_set$set.txt"), comments = true)
    for (col, i) in enumerate(picked)
        c = findfirst(==(i), momenta)
        c === nothing && error("momentum $i was not sampled")
        global ax = Axis(fig[row, col], yscale = log10, yticks = decade_ticks, yminorticksvisible = true,
            yminorticks = IntervalsBetween(9), xlabel = xlabel, titlesize = 12,
            ylabel = col == 1 ? "relative $name-error" : "", title = "($(Char('a' + length(picked) * (row - 1) + col - 1))) $(label_of(i))")
        for (k, P) in enumerate(sort(unique(Int.(d[:, 2])); rev = true))
            r = d[Int.(d[:, 2]) .== P, :]
            η = r[:, 5 + c]
            scatterlines!(ax, r[:, 1], max.(η, 1e-12), color = colors[k], markersize = 6, linewidth = 1,
                label = @sprintf("P = %d, ε = %.1f meV", P, 1e3 * r[1, 3]))
            @printf("%s, q %d, P %d: largest %.2e, smallest %.2e\n", name, i, P, maximum(η), minimum(η))
        end
        f === nothing || hlines!(ax, [f], color = :gray, linestyle = :dash, linewidth = 1, label = "single-precision floor")
    end
end
Label(fig[0, :], titles[set], fontsize = 13, font = :bold)
Legend(fig[3, :], ax, orientation = :horizontal, framevisible = false, labelsize = 10, nbanks = 2)
save_both(fig, "errors_WL_set$set")
