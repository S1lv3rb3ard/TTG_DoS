# DoS W-check figure: the moiré-cell DoS of θ = (−1.4°, 0°, 2.8°) at N = 6 for W = 0.25, 0.30, 0.40 (dos_wcheck.jl),
# and the difference to W = 0.40.
#     julia --project=<env with CairoMakie> scripts/plot_dos_wcheck.jl <runs dir> <output dir>
using CairoMakie, Printf

runs, out = ARGS[1], ARGS[2]
mkpath(out)
const E = range(-0.2, 0.2; length = 4001)
const Ws = (0.25, 0.30, 0.40)
D = Dict(W => read!(joinpath(runs, @sprintf("dos_wcheck_set1_W%.2f.f64", W)), Vector{Float64}(undef, length(E))) for W in Ws)
fig = Figure(size = (720, 560))
ax1 = Axis(fig[1, 1], ylabel = "DoS (1/eV)", titlesize = 12,
    title = "θ = (−1.4°, 0°, 2.8°), N = 6, L = 47.375 Å⁻¹, ε = 4.3 meV")
ax2 = Axis(fig[2, 1], xlabel = "E (eV)", ylabel = "difference to W = 0.40", titlesize = 12)
colors = Makie.wong_colors()
for (c, W) in enumerate(Ws)
    lines!(ax1, E, D[W], color = colors[c], linewidth = 1, label = @sprintf("W = %.2f Å⁻¹", W))
    W == 0.40 || lines!(ax2, E, D[W] .- D[0.40], color = colors[c], linewidth = 1)
end
axislegend(ax1, position = :lt, labelsize = 10)
linkxaxes!(ax1, ax2); xlims!(ax1, -0.2, 0.2)
save(joinpath(out, "dos_wcheck_set1.pdf"), fig); save(joinpath(out, "dos_wcheck_set1.png"), fig, px_per_unit = 2)
