# After chain2 (line cuts): extend the θ₁ DoS from N* = 24 to N* = 48 and recompute the N-errors.
#     julia scripts/chain3.jl      (from the repository root)
const here = dirname(@__DIR__)
const jl = joinpath(Sys.BINDIR, Base.julia_exename())
logio = open(joinpath(here, "chain3.log"), "a")
say(x...) = (println(logio, x...); flush(logio))
function job(name, cmd)
    say("start ", name, " ", time())
    ok = success(pipeline(Cmd(cmd; dir = here, ignorestatus = true); stdout = joinpath(here, name * ".out"), stderr = joinpath(here, name * ".err")))
    say(ok ? "done " : "FAILED ", name, " ", time())
    return ok
end
say("waiting for chain2.log 'chain2 finished' ", time())
while !occursin("chain2 finished", read(joinpath(here, "chain2.log"), String))
    sleep(60)
end
job("dos_extend1", `$jl --project=env scripts/dos_extend.jl dos_set1_W0.30_L47.375_N24_P3472 2`) &&
    job("dos_prod1_N48", `$jl --project=env --threads=8 scripts/dos_production.jl 1 0.30 47.375 48`)
say("chain3 finished ", time())
