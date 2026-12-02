# DoS figure (Fig. 5.5) and N-error figure (Fig. 5.4) for θ = (−1.4°, 0°, 2.8°), from
# dos_production.jl: runs/dosN_set1.txt and runs/dosN_set1_N<N>.f64 (DoS on E = range(−0.2, 0.2, 4001)).
#     julia --project=<env with CairoMakie> scripts/plot_dos.jl <runs dir> <output dir>
using CairoMakie, DelimitedFiles, Printf

runs, out = ARGS[1], ARGS[2]
mkpath(out)
const E = range(-0.2, 0.2; length = 4001)
header = filter(startswith("# set"), readlines(joinpath(runs, "dosN_set1.txt")))[1]
d = readdlm(joinpath(runs, "dosN_set1.txt"), comments = true)
Ns = Int.(d[:, 1]); Nstar = maximum(Ns)
W, L, P = (parse(Float64, match(Regex("$k ([\\d.]+)"), header)[1]) for k in ("W", "L", "P"))
load(N) = read!(joinpath(runs, @sprintf("dosN_set1_N%d.f64", N)), Vector{Float64}(undef, length(E)))
save_both(fig, name) = (save(joinpath(out, name * ".pdf"), fig); save(joinpath(out, name * ".png"), fig, px_per_unit = 2))
info = @sprintf("W = %.2f Å⁻¹, L = %.3f Å⁻¹, P = %d, ε = 4.3 meV", W, L, P)

# DoS
fig = Figure(size = (720, 340))
ax = Axis(fig[1, 1], xlabel = "E (eV)", ylabel = "DoS (1/eV)", titlesize = 12,
    title = "θ = (−1.4°, 0°, 2.8°), N = $Nstar, $info")
lines!(ax, E, load(Nstar), color = :black, linewidth = 1.2)
xlims!(ax, -0.1, 0.1)
save_both(fig, "dos_set1")

# N-error
sub = Ns[Ns .< Nstar]
fig = Figure(size = (520, 360))
ax = Axis(fig[1, 1], yscale = log10, xlabel = "N", ylabel = "relative N-error", titlesize = 12, xticks = sub, yticks = (10.0 .^ (-3:1), ["10⁻³", "10⁻²", "10⁻¹", "1", "10"]),
    yminorticksvisible = true, yminorticks = IntervalsBetween(9), title = "θ = (−1.4°, 0°, 2.8°), N* = $Nstar, $info")
scatterlines!(ax, sub, d[Ns .< Nstar, 3], color = Makie.wong_colors()[1], label = "Σ = [−0.1, 0.1] eV")
scatterlines!(ax, sub, d[Ns .< Nstar, 2], color = Makie.wong_colors()[2], linestyle = :dash, label = "Σ = [−0.2, 0.2] eV")
axislegend(ax, position = :rt, labelsize = 10)
save_both(fig, "nerror_set1")
for (N, e2, e1) in zip(Ns, d[:, 2], d[:, 3]); @printf("N %2d: %.3e (±0.2 eV), %.3e (±0.1 eV)\n", N, e2, e1); end
