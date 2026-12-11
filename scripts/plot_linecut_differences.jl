# Difference of the tight-binding and the continuum momentum LDoS along the line cuts K₁–K₂–Γ₁₂–Γ₂₃–K₂–K₃:
#     D(q, E) = F_TB(q, E) − F_BM(q, E),
# with F_TB and F_BM the momentum LDoS of the tight-binding and of the continuum model (the two panels of
# plot_linecuts.jl), for every angle triple whose two runs are present.
#     julia --project=<env with CairoMakie> scripts/plot_linecut_differences.jl <runs dir> <output dir> <ε meV tag, e.g. 2.20> [suffix, e.g. _Nq120]
# Input: runs/linecut_set<k>_{continuum,tb}_W*_L*_P*<suffix>/ldos_gauss<tag>meV.f32 from ldos_from_runs.jl.
# Output, per triple: linecut_difference_set<k><suffix>.{pdf,png} (colour map of D over momentum and energy, colour
# range ±5 /eV as in the line cuts) and linecut_difference_surface_set<k><suffix>.png (the same D as a surface).
# The momentum axis is drawn with equal width per segment, as in plot_linecuts.jl.
using CairoMakie, Printf

runs, out, tag = ARGS[1], ARGS[2], ARGS[3]
suffix = length(ARGS) ≥ 4 ? ARGS[4] : ""
mkpath(out)
const E = range(-0.2, 0.2; length = 801)
const ticks_labels = ["K₁", "K₂", "Γ₁₂", "Γ₂₃", "K₂", "K₃"]
const sets = ((1, "θ = (−1.4°, 0°, 2.8°)"), (2, "θ = (−√3/2°, 0°, √2/2°)"), (5, "θ = (−0.7°, 0°, 1.4°)"), (6, "θ = (−1.1°, 0°, 1.1°)"))

function folder(k, name)
    pattern = Regex("^linecut_set$(k)_$(name)_W[\\d.]+_L[\\d.]+_P\\d+" * suffix * "\$")
    c = filter(d -> occursin(pattern, d) && isdir(joinpath(runs, d)), readdir(runs))
    isempty(c) && return nothing
    length(c) == 1 || error("several $name folders for set $k: $c")
    return joinpath(runs, only(c))
end
function load(dir)
    f = joinpath(dir, "ldos_gauss$(tag)meV.f32")
    isfile(f) || return nothing
    raw = reinterpret(Float32, read(f))
    return Float64.(reshape(raw, length(raw) ÷ length(E), length(E)))
end
parameters(dir) = (m = match(r"_W([\d.]+)_L([\d.]+)_P(\d+)", basename(dir)); (W = m[1], L = m[2], P = m[3]))

for (k, title) in sets
    dirs = (folder(k, "tb"), folder(k, "continuum"))
    any(isnothing, dirs) && (println("set $k: run folders missing, skipped"); continue)
    F_TB, F_BM = load.(dirs)
    (isnothing(F_TB) || isnothing(F_BM)) && (println("set $k: ldos_gauss$(tag)meV.f32 missing, skipped"); continue)
    size(F_TB) == size(F_BM) || error("set $k: the two line cuts have different sizes")
    D = F_TB .- F_BM
    n = size(D, 1)
    x = (0:n-1) ./ (n - 1)
    p = parameters(dirs[1])
    heading = "tight-binding − continuum, $title, W = $(p.W) Å⁻¹, L = $(p.L) Å⁻¹, P = $(p.P), ε = $tag meV"
    i = argmax(abs.(D))
    @printf("set %d: %d momenta, max |D| = %.2f /eV at momentum %d, E = %.1f meV (max F_TB %.2f, max F_BM %.2f), mean |D| = %.3f /eV\n",
        k, n, abs(D[i]), i[1], 1000 * E[i[2]], maximum(F_TB), maximum(F_BM), sum(abs, D) / length(D))

    # colour map of D over momentum and energy
    fig = Figure(size = (720, 330))
    ax = Axis(fig[1, 1], ylabel = "E (eV)", titlesize = 12, title = heading)
    hm = heatmap!(ax, x, E, D, colormap = :balance, colorrange = (-5, 5), rasterize = 2)
    ax.xticks = ((0:5) ./ 5, ticks_labels)
    vlines!(ax, (0:5) ./ 5, color = :gray, linewidth = 0.5)
    xlims!(ax, 0, 1)
    Colorbar(fig[1, 2], hm, label = "difference of the momentum LDoS (1/eV)")
    save(joinpath(out, "linecut_difference_set$k" * suffix * ".pdf"), fig)
    save(joinpath(out, "linecut_difference_set$k" * suffix * ".png"), fig, px_per_unit = 2)

    # the same D as a surface (heights are not cut; the colours are those of the map above)
    fig3 = Figure(size = (900, 560))
    ax3 = Axis3(fig3[1, 1], xlabel = "momentum", ylabel = "E (eV)", zlabel = "difference (1/eV)", titlesize = 12, title = heading,
        azimuth = -0.35π, elevation = 0.22π, aspect = (2.2, 1.4, 0.8), xticks = ((0:5) ./ 5, ticks_labels))
    sf = surface!(ax3, x, E, D, colormap = :balance, colorrange = (-5, 5), shading = NoShading)
    Colorbar(fig3[1, 2], sf, label = "difference of the momentum LDoS (1/eV)")
    save(joinpath(out, "linecut_difference_surface_set$k" * suffix * ".png"), fig3, px_per_unit = 2)
end
