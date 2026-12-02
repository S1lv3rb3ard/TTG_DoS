# W- and L-errors of the momentum LDoS for the error figure (Fig. 5.3), tight-binding model with the refit (6, 7):
#
#   julia --project=env --threads=12 scripts/errors.jl 1 2 5
#
# Per set, at the 11 momenta 1:30:301 of the line cut (Nq = 60):
#   W-error: choose_W at L = L_A with 12 log-spaced W from W_lo to 0.95 W_ref against W_ref (the moments are kept in
#            runs/errW_set<k>_L<L_A>_P<P>/, or runs/errW_set<k>_from<W_lo>_L<L_A>_P<P>/ when W_lo is not W₁);
#   L-error: sweep_L at the W of the line cut with L = L_ref (0.2, 0.3, …, 0.9) against L_ref (runs/errL_set<k>_W<W>_P<P>/).
# Both at the scale s = 0.95/B_H of the line cuts (B_H from W_ref) with P moments (P s ε = 4, ε = 2.2 meV).
# Afterwards the relative errors (5.2) on Σ = [−0.2, 0.2] eV (4001 energies) are evaluated from the stored moments for
# P_k = P/2^k, k = 0, …, 3, each with the Gaussian kernel of width ε_k = 4/(s P_k), and written to
# runs/errW_set<k>.txt and runs/errL_set<k>.txt: one line per (parameter, P_k) with the largest and the median error over
# the momenta, then the error at every momentum.
# If `wait` is the first argument, the script first waits until linecuts.log ends with "all done" (the GPU is shared).
using UnrelaxedTTG, CUDA, Printf, LinearAlgebra, SparseArrays, Statistics
const here = dirname(@__DIR__)
include(joinpath(here, "examples", "choose_W.jl"))

const ε = 0.0022
const momenta = 1:30:301
const E = range(-0.2, 0.2; length = 4001)
const PLAN = Dict(      # L_A, W_ref and L_ref as in linecuts.jl; W₁ of the rule (5.3)–(5.5); W_lo the smallest W of the W-error
    1 => (L_A = 66.325, W₁ = 0.311, W_lo = 0.20, W_ref = 0.4742, L_ref = 94.75),   # W_lo above the connectivity bound 0.191
    2 => (L_A = 61.12, W₁ = 0.117, W_lo = 0.117, W_ref = 0.3771, L_ref = 84.04),
    5 => (L_A = 132.65, W₁ = 0.1558, W_lo = 0.1558, W_ref = 0.48, L_ref = 189.5),
)
const runs = joinpath(here, "runs")
logio = open(joinpath(here, "errors.log"), "a")
say(x...) = (println(logio, x...); flush(logio))

args = copy(ARGS)
if !isempty(args) && args[1] == "wait"
    popfirst!(args)
    say("waiting for the line cuts ", time())
    while !(isfile(joinpath(here, "linecuts.log")) && occursin("all done", read(joinpath(here, "linecuts.log"), String)))
        sleep(60)
    end
end

"""Relative errors (5.2) from stored moments: rows (parameter, P_k), columns momenta."""
function errors_from_moments(dir, prefix, values, ref, s, P)
    rows = []
    for k in 0:3
        Pₖ = P ÷ 2^k
        kernel = Gaussian(4 / (s * Pₖ))
        load(v, i) = read!(joinpath(dir, @sprintf("mu_%s%.6f_q%04d.bin", prefix, v, i)), Vector{Float64}(undef, P))[1:Pₖ]
        F_ref = Dict(i => kpm_density(load(ref, i), s, E; kernel) for i in momenta)
        for v in values
            η = zeros(length(momenta))
            Threads.@threads for c in eachindex(momenta)
                i = momenta[c]
                η[c] = relative_difference(kpm_density(load(v, i), s, E; kernel), F_ref[i])
            end
            push!(rows, (v, Pₖ, kernel.ε, η))
        end
    end
    return rows
end
function write_errors(file, name, rows)
    open(file, "w") do io
        println(io, "# ", name, " P eps_eV max_over_momenta median_over_momenta, then the error at the momenta ", join(momenta, " "))
        for (v, Pₖ, εₖ, η) in rows
            @printf(io, "%.6f %d %.6g %.6e %.6e", v, Pₖ, εₖ, maximum(η), median(η))
            foreach(x -> @printf(io, " %.6e", x), η); println(io)
        end
    end
end

for set in (isempty(args) ? (1, 2, 5) : parse.(Int, args))
    p = PLAN[set]
    θ = triple_parameters(set)[1]
    model = Model(Stack(1.42 * √3, θ); τ = 8.5, δ = 6.5)
    B_H = spectral_bound(model, p.W_ref)[1]
    s = 0.95 / B_H
    P = round(Int, 4 / (s * ε))
    kernel = Gaussian(ε)
    say("=== set ", set, " θ = ", θ, ": B_H = ", B_H, ", s = ", s, ", P = ", P, ", ", time())
    # W-error
    Ws = round.(exp.(range(log(p.W_lo), log(0.95 * p.W_ref); length = 12)); digits = 4)
    dW = joinpath(runs, p.W_lo == p.W₁ ? @sprintf("errW_set%d_L%.3f_P%d", set, p.L_A, P) :
                        @sprintf("errW_set%d_from%.3f_L%.3f_P%d", set, p.W_lo, p.L_A, P))
    if !isfile(joinpath(dW, "result.txt"))
        t = @elapsed open(joinpath(runs, @sprintf("errW_set%d.log", set)), "a") do io
            choose_W(; set, L = p.L_A, P, candidates = Ws, W_ref = p.W_ref, momenta, directory = dW, log = io, kernel)
        end
        say("set ", set, ": W sweep done in ", round(t, digits = 1), " s")
    end
    write_errors(joinpath(runs, "errW_set$set.txt"), "W", errors_from_moments(dW, "W", Ws, p.W_ref, s, P))
    say("set ", set, ": W-errors written")
    # L-error at the W of the line cut
    W = Dict(first(split(l)) => parse(Float64, last(split(l)))
             for l in eachline(joinpath(runs, @sprintf("choose_W_set%d_L%.3f_P%d", set, p.L_A, P), "result.txt")))["chosen_W"]
    Ls = round.(p.L_ref .* (0.2:0.1:0.9); digits = 3)
    dL = joinpath(runs, @sprintf("errL_set%d_W%.3f_P%d", set, W, P))
    done = joinpath(dL, "done.txt")
    if !isfile(done)
        t = @elapsed open(joinpath(runs, @sprintf("errL_set%d.log", set)), "a") do io
            sweep_L(; set, W, Ls, L_ref = p.L_ref, P, B_H, momenta, directory = dL, log = io, kernel)
        end
        write(done, "done\n")
        say("set ", set, ": L sweep at W = ", W, " done in ", round(t, digits = 1), " s")
    end
    write_errors(joinpath(runs, "errL_set$set.txt"), "L", errors_from_moments(dL, "L", Ls, p.L_ref, s, P))
    say("set ", set, ": L-errors written")
end
say("all done ", time())
