# Figures 5.1 and 5.2 (and the same for the half-angle triple): momentum LDoS along K₁–K₂–Γ₁₂–Γ₂₃–K₂–K₃,
# (a) continuum model of Appendix G, (b) tight-binding model with the refit (6, 7), both with the Gaussian kernel.
#     julia --project=<env with CairoMakie> scripts/plot_linecuts.jl <runs dir> <output dir> <ε meV tag, e.g. 2.20> [suffix, e.g. _Nq120]
# Input: runs/linecut_set<k>_{continuum,tb}_W*_L*_P*<suffix>/ldos_gauss<tag>meV.f32 from ldos_from_runs.jl;
# output figures/linecut_set<k><suffix>.{pdf,png}.
# The momentum axis is drawn with equal width per segment, as in the arXiv figures.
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
    n = length(raw) ÷ length(E)
    return Float64.(reshape(raw, n, length(E)))
end
parameters(dir) = (m = match(r"_W([\d.]+)_L([\d.]+)_P(\d+)", basename(dir)); (W = m[1], L = m[2], P = m[3]))
save_both(fig, name) = (save(joinpath(out, name * ".pdf"), fig); save(joinpath(out, name * ".png"), fig, px_per_unit = 2))

for (k, title) in sets
    dirs = (folder(k, "continuum"), folder(k, "tb"))
    any(isnothing, dirs) && (println("set $k: run folders missing, skipped"); continue)
    F = load.(dirs)
    any(isnothing, F) && (println("set $k: ldos_gauss$(tag)meV.f32 missing, skipped"); continue)
    n = size(F[1], 1)
    x = (0:n-1) ./ (n - 1)
    fig = Figure(size = (720, 600))
    for (row, (Z, dir, name)) in enumerate(zip(F, dirs, ("(a) continuum model", "(b) tight-binding model")))
        p = parameters(dir)
        ax = Axis(fig[row, 1], ylabel = "E (eV)", titlesize = 12,
            title = "$name, $title, W = $(p.W) Å⁻¹, L = $(p.L) Å⁻¹, P = $(p.P), ε = $tag meV")
        hm = heatmap!(ax, x, E, Z, colormap = Reverse(:magma), colorrange = (0, 5), rasterize = 2)
        ax.xticks = ((0:5) ./ 5, ticks_labels)
        vlines!(ax, (0:5) ./ 5, color = :gray, linewidth = 0.5)
        xlims!(ax, 0, 1)
        Colorbar(fig[row, 2], hm, label = "momentum LDoS (1/eV)")
        @printf("set %d %s: %d momenta, max LDoS %.2f /eV\n", k, name, n, maximum(Z))
    end
    save_both(fig, "linecut_set$k" * suffix)
end
