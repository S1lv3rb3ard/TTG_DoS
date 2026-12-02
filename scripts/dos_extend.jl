# Extends a finished moiré-cell DoS run from N* to k N* grid points per side.
# Grid point n ∈ {0, …, N* − 1}² of the old run is point k n of the new one (r = M n / N*
# = M (k n) / (k N*), bit for bit), so its moments are copied (index 1 + n₁ + N* n₂ ↦ 1 + k n₁ + k N* k n₂) and
# meta.txt is the old one with N replaced; dos_production.jl with N = k N* then computes only the new points.
# The old runs/dosN_set<set>.txt is kept as dosN_set<set>_Nstar<N*>.txt.
#
#   julia --project=env scripts/dos_extend.jl <old run folder name> <k>
using Printf
const here = dirname(@__DIR__)
const runs = joinpath(here, "runs")
old, k = ARGS[1], parse(Int, ARGS[2])
m = match(r"^dos_set(\d+)_W([\d.]+)_L([\d.]+)_N(\d+)_P(\d+)$", old)
set, Nold, P = parse(Int, m[1]), parse(Int, m[4]), parse(Int, m[5])
Nnew = k * Nold
new = joinpath(runs, @sprintf("dos_set%d_W%s_L%s_N%d_P%d", set, m[2], m[3], Nnew, P))
mkpath(new)
lines = readlines(joinpath(runs, old, "meta.txt"))
count(startswith("N "), lines) == 1 || error("meta.txt of $old has no single N line")
meta = join([startswith(l, "N ") ? "N $Nnew" : l for l in lines], "\n") * "\n"
isfile(joinpath(new, "meta.txt")) || write(joinpath(new, "meta.txt"), meta)
read(joinpath(new, "meta.txt"), String) == meta || error("$new/meta.txt differs from the extended meta")
copied = 0
for g in 1:6, n₂ in 0:Nold-1, n₁ in 0:Nold-1
    src = joinpath(runs, old, @sprintf("mu_g%d_n%04d.bin", g, 1 + n₁ + Nold * n₂))
    dst = joinpath(new, @sprintf("mu_g%d_n%04d.bin", g, 1 + k * n₁ + Nnew * k * n₂))
    filesize(src) == 8P || error("$src is incomplete")
    isfile(dst) || (cp(src, dst); global copied += 1)
end
f = joinpath(runs, "dosN_set$set.txt")
isfile(f) && !isfile(joinpath(runs, "dosN_set$(set)_Nstar$Nold.txt")) && cp(f, joinpath(runs, "dosN_set$(set)_Nstar$Nold.txt"))
println("$copied of $(6Nold^2) points copied to $new")
