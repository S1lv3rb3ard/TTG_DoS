# Line cuts with more momenta:
# Nq = 120 steps per segment (601 momenta) instead of 60, at the W, L, P and B_H of the existing Nq = 60 runs.
# The momenta of the Nq = 60 run are those with odd index of the Nq = 120 run (index i ↦ 2i − 1); their moments are
# copied, so only the 300 new momenta are computed.
#
#   julia --project=env --threads=12 scripts/linecuts_fine.jl 1 2 5
#
# Writes runs/<old folder name>_Nq120/ (and .log); a finished folder is skipped (the runs resume).
using UnrelaxedTTG, CUDA, Printf, LinearAlgebra, SparseArrays
const here = dirname(@__DIR__)
include(joinpath(here, "examples", "production_linecut_gpu.jl"))
const runs = joinpath(here, "runs")
const Nq_old, Nq_new = 60, 120
logio = open(joinpath(here, "linecuts_fine.log"), "a")
say(x...) = (println(logio, x...); flush(logio))
meta(dir) = Dict(first(split(l, ' '; limit = 2)) => last(split(l, ' '; limit = 2)) for l in eachline(joinpath(dir, "meta.txt")) if occursin(' ', l))

for set in (isempty(ARGS) ? (1, 2, 5) : parse.(Int, ARGS)), name in ("tb", "continuum")
    old = only(filter(d -> startswith(d, "linecut_set$(set)_$(name)_") && !endswith(d, "_Nq120") && isdir(joinpath(runs, d)), readdir(runs)))
    m = meta(joinpath(runs, old))
    parse(Int, m["Nq"]) == Nq_old || error("$old: Nq is not $Nq_old")
    W, L, P, B_H = parse(Float64, m["W"]), parse(Float64, m["L"]), parse(Int, m["P"]), parse(Float64, m["B_H"])
    new = joinpath(runs, old * "_Nq120")
    continuum = name == "continuum" ? true : nothing
    args = (; set, P, Nq = Nq_new, directory = new, W, L, B_H, precision = ComplexF32, drop = 1e-5, continuum, consumers = 1)
    open(new * ".log", "a") do io
        linecut_gpu(; args..., budget = 0, log = io)                  # writes meta.txt (checked against a resumed run), computes nothing
        copied = 0
        for i in 1:(5Nq_old + 1)
            target = joinpath(new, @sprintf("mu_%04d.bin", 2i - 1))
            isfile(target) && continue
            cp(joinpath(runs, old, @sprintf("mu_%04d.bin", i)), target); copied += 1
        end
        say(@sprintf("set %d %s: %d moments copied from %s", set, name, copied, old))
        t = @elapsed linecut_gpu(; args..., log = io)
        say(@sprintf("set %d %s: Nq = %d line cut done in %.1f s", set, name, Nq_new, t))
    end
end
say("all done ", time())
