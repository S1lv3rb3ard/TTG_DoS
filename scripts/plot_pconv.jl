# P-convergence figure: relative error of δ_ε^P against all stored moments at fixed ε, as a function of P s ε,
# (a) momentum LDoS of the θ₁ line cut (largest over 31 momenta), (b) DoS of θ₁ at N = 24; dotted: the bound (2.82) of
# Lemma 2.6 in the normalization of the error (column 6 of the output of p_convergence.jl), for P s ε ≥ 1.
#     julia --project=<env with CairoMakie> scripts/plot_pconv.jl <runs dir> <output dir>
using CairoMakie, DelimitedFiles, Printf

runs, out = ARGS[1], ARGS[2]
mkpath(out)
superscript(n) = join(Dict('-' => '⁻', '0' => '⁰', '1' => '¹', '2' => '²', '3' => '³', '4' => '⁴', '5' => '⁵', '6' => '⁶', '7' => '⁷',
    '8' => '⁸', '9' => '⁹')[c] for c in string(n))
const decade_ticks = (10.0 .^ (-16:2:4), [k == 0 ? "1" : "10" * superscript(k) for k in -16:2:4])
fig = Figure(size = (820, 380))
colors = Makie.wong_colors()
local ax
for (col, (file, title, column)) in enumerate((("pconv_linecut_set1.txt", "(a) momentum LDoS, θ = (−1.4°, 0°, 2.8°), largest over 31 momenta", 4),
                                                ("pconv_dos_set1.txt", "(b) DoS, θ = (−1.4°, 0°, 2.8°), N = 24", 4)))
    d = readdlm(joinpath(runs, file), comments = true)
    global ax = Axis(fig[1, col], yscale = log10, yticks = decade_ticks, xlabel = "P s ε", ylabel = col == 1 ? "relative P-error" : "",
        title = title, titlesize = 11, xticks = 0:1:8)
    for (c, ε) in enumerate(sort(unique(d[:, 1])))
        r = d[d[:, 1] .== ε, :]
        lines!(ax, r[:, 3], max.(r[:, column], 1e-17), color = colors[c], linewidth = 1.5, label = @sprintf("ε = %.1f meV", 1e3ε))
        lines!(ax, r[:, 3], max.(r[:, 6], 1e-17), color = colors[c], linewidth = 1, linestyle = :dot)
        i4 = argmin(abs.(r[:, 3] .- 4))
        @printf("%s, ε = %.2f meV: at P s ε = %.2f error %.2e, bound (2.82) %.2e (ratio %.1f), code bound %.2e\n", file, 1e3ε,
            r[i4, 3], r[i4, column], r[i4, 6], r[i4, 6] / r[i4, column], r[i4, 7])
    end
    vlines!(ax, [4.0], color = :gray, linestyle = :dash, linewidth = 1)
    ylims!(ax, 1e-16, 1e4)
    axislegend(ax, position = :lb, labelsize = 10)
end
Label(fig[2, 1:2], "solid: measured error; dotted: the bound 20 exp(−P²s²ε²/2)/(π P s ε²) of the Chebyshev tail in the same normalization, for P s ε ≥ 1; dashed: P s ε = 4", fontsize = 10)
save(joinpath(out, "pconv_set1.pdf"), fig); save(joinpath(out, "pconv_set1.png"), fig, px_per_unit = 2)
