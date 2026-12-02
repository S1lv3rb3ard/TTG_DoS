# GPU jobs of 2026-11-21 afternoon, one after another:
#   0. wait until linecuts_fine.log contains "all done" (Nq = 120 line cuts of sets 1, 2, 5)
#   1. ldos_from_runs.jl 0.0022 on the *_Nq120 folders
#   2. linecuts.jl 6            (θ = (−1.1, 0, 1.1): W and L sweeps, line cuts with Nq = 120)
#   3. ldos_from_runs.jl 0.0022 on the set-6 line-cut folders
#     julia scripts/chain2.jl      (from the repository root)
const here = dirname(@__DIR__)
const runs = joinpath(here, "runs")
const jl = joinpath(Sys.BINDIR, Base.julia_exename())
logio = open(joinpath(here, "chain2.log"), "a")
say(x...) = (println(logio, x...); flush(logio))
function job(name, cmd)
    say("start ", name, " ", time())
    ok = success(pipeline(Cmd(cmd; dir = here, ignorestatus = true); stdout = joinpath(here, name * ".out"), stderr = joinpath(here, name * ".err")))
    say(ok ? "done " : "FAILED ", name, " ", time())
    return ok
end
linecut_folders(f) = [joinpath(runs, d) for d in readdir(runs) if startswith(d, "linecut_") && isdir(joinpath(runs, d)) && f(d)]

say("waiting for linecuts_fine.log 'all done' ", time())
while !(isfile(joinpath(here, "linecuts_fine.log")) && occursin("all done", read(joinpath(here, "linecuts_fine.log"), String)))
    sleep(30)
end
job("ldos_Nq120", `$jl --project=env --threads=12 scripts/ldos_from_runs.jl 0.0022 $(linecut_folders(d -> endswith(d, "_Nq120") && !startswith(d, "linecut_set6_")))`)
job("linecuts6", `$jl --project=env --threads=12 scripts/linecuts.jl 6`) &&
    job("ldos_set6", `$jl --project=env --threads=12 scripts/ldos_from_runs.jl 0.0022 $(linecut_folders(d -> startswith(d, "linecut_set6_")))`)
say("chain2 finished ", time())
