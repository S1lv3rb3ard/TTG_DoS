# Runs the remaining GPU jobs one after another (plan of 2026-11-21:
# line cuts for all three triples, W/L errors and DoS with N-error for θ₁ only):
#   0. (with `wait`) wait until linecuts.log contains "all done" (the half-angle continuum line cut, started separately)
#   1. linecuts.jl 5            (without `wait`: resumes the continuum line cut of the half-angle triple)
#   2. errors.jl 1              (W- and L-errors for θ₁ only)
#   3. dos_production.jl 1 0.30 47.375 24   (DoS and N-error, θ₁)
#     julia scripts/chain.jl [wait]      (from the repository root)
const here = dirname(@__DIR__)
const jl = joinpath(Sys.BINDIR, Base.julia_exename())
waiting = !isempty(ARGS) && ARGS[1] == "wait"
jobs = [
    ("linecuts5", `$jl --project=env --threads=12 scripts/linecuts.jl 5`),
    ("errors1", `$jl --project=env --threads=12 scripts/errors.jl 1`),
    ("dos_prod1", `$jl --project=env --threads=8 scripts/dos_production.jl 1 0.30 47.375 24`),
]
logio = open(joinpath(here, "chain.log"), "a")
if waiting
    println(logio, "waiting for linecuts.log 'all done' ", time()); flush(logio)
    while !occursin("all done", read(joinpath(here, "linecuts.log"), String))
        sleep(30)
    end
    popfirst!(jobs)
end
for (name, cmd) in jobs
    println(logio, "start ", name, " ", time()); flush(logio)
    ok = success(pipeline(Cmd(cmd; dir = here, ignorestatus = true); stdout = joinpath(here, name * ".out"), stderr = joinpath(here, name * ".err")))
    println(logio, ok ? "done " : "FAILED ", name, " ", time()); flush(logio)
end
println(logio, "chain finished ", time()); flush(logio)
