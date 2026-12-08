# Complete rerun of the Results figures with the cutoff τ = 8.5, δ = 1 (`CUTOFF`), the continuum model with the
# corrected sign and ω₀ = ω₁ = 0.104 eV, and the default Gaussian kernel (version 0.9.0, 8 December 2026).
# One GPU job after another; every job is resumable, and a job whose line is "done" in chain4.log is skipped
# when the chain is started again.
#     julia scripts/chain4.jl      (from the repository root)
const here = dirname(@__DIR__)
const runs = joinpath(here, "runs")
const jl = joinpath(Sys.BINDIR, Base.julia_exename())
const logfile = joinpath(here, "chain4.log")
finished = isfile(logfile) ? [split(l)[2] for l in eachline(logfile) if startswith(l, "done ")] : String[]
logio = open(logfile, "a")
say(x...) = (println(logio, x...); flush(logio))
function job(name, cmd)
    name in finished && return true
    say("start ", name, " ", time())
    ok = success(pipeline(Cmd(cmd; dir = here, ignorestatus = true); stdout = joinpath(here, name * ".out"), stderr = joinpath(here, name * ".err")))
    say(ok ? "done " : "FAILED ", name, " ", time())
    return ok
end
linecut_folders(f) = [joinpath(runs, d) for d in readdir(runs) if startswith(d, "linecut_") && isdir(joinpath(runs, d)) && f(d)]
dos_folder(N) = only(filter(d -> startswith(d, "dos_set1_W0.30_L47.375_N$(N)_P") && isdir(joinpath(runs, d)), readdir(runs)))

ok = job("linecuts_1", `$jl --project=env --threads=12 scripts/linecuts.jl 1`) &&            # W, L, line cuts (Nq = 60), θ₁
    job("linecuts_fine_1", `$jl --project=env --threads=12 scripts/linecuts_fine.jl 1`) &&    # 601 momenta
    job("ldos_1", `$jl --project=env --threads=12 scripts/ldos_from_runs.jl 0.0022 $(linecut_folders(d -> startswith(d, "linecut_set1_") && endswith(d, "_Nq120")))`)
for set in (2, 6, 5)
    global ok
    ok = ok && job("linecuts_$set", `$jl --project=env --threads=12 scripts/linecuts.jl $set`)
    set == 6 || (ok = ok && job("linecuts_fine_$set", `$jl --project=env --threads=12 scripts/linecuts_fine.jl $set`))
    ok = ok && job("ldos_$set", `$jl --project=env --threads=12 scripts/ldos_from_runs.jl 0.0022 $(linecut_folders(d -> startswith(d, "linecut_set$(set)_") && endswith(d, "_Nq120")))`)
end
ok = ok && job("errors_1", `$jl --project=env --threads=12 scripts/errors.jl 1`) &&            # W- and L-errors, θ₁
    job("dos_wcheck_1", `$jl --project=env --threads=6 scripts/dos_wcheck.jl`) &&              # DoS: W .25, .30, .40 at N = 6
    job("dos_prod_1_N24", `$jl --project=env --threads=8 scripts/dos_production.jl 1 0.30 47.375 24`) &&
    job("pconv", `$jl --project=env --threads=12 scripts/p_convergence.jl`) &&
    job("dos_extend_1", `$jl --project=env scripts/dos_extend.jl $(dos_folder(24)) 2`) &&
    job("dos_prod_1_N48", `$jl --project=env --threads=8 scripts/dos_production.jl 1 0.30 47.375 48`)
say(ok ? "chain4 finished " : "chain4 STOPPED ", time())
