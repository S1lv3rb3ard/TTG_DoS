# Line cuts of the Results figures (refit (6,7), Gaussian kernel, P s ε = 4), for the angle sets
# given on the command line (default 1 2 5; set 6 = (−1.1, 0, 1.1) added 21 Nov 2026 with Nq = 120):
#
#   julia --project=env --threads=12 scripts/linecuts.jl 1 2 5
#
# Per set: (1) choose_W at L_A and P (Gaussian kernel of width ε), (2) sweep_L at the chosen W,
# L chosen as the smallest of Ls whose largest difference is at most the floor measured in (1)
# (the largest of Ls if none), (3) the tight-binding line cut and (4) the continuum line cut
# (Appendix G, ω₀ = ω₁ = 0.104 eV from version 0.9.0, v_F of the intralayer model) at (W, L, P), Nq = 60 unless PLAN gives Nq,
# at the scale of W_ref. Each step writes its own folder in runs/; a step whose result exists
# is skipped (the line cuts resume).
using UnrelaxedTTG, CUDA, Printf, LinearAlgebra, SparseArrays
const here = dirname(@__DIR__)
const ex = joinpath(here, "examples")
include(joinpath(ex, "choose_W.jl"))
include(joinpath(ex, "production_linecut_gpu.jl"))

const ε = 0.0022                               # eV, Gaussian width of the line cuts
const PLAN = Dict(
    1 => (L_A = 66.325, candidates = (0.30, 0.35, 0.40, 0.45), W_ref = 0.4742, Ls = (47.375, 56.85, 66.325, 75.8), L_ref = 94.75),
    2 => (L_A = 61.12, candidates = (0.20, 0.25, 0.30), W_ref = 0.3771, Ls = (45.84, 53.48, 61.12, 68.76), L_ref = 84.04),
    # set 5: the reference matrices have about 4.5 million rows; with three of them prepared in advance the assembly
    # ran out of memory (64 GB) on 8 December 2026, so only one is prepared ahead
    5 => (L_A = 132.65, candidates = (0.25, 0.30, 0.35, 0.40), W_ref = 0.48, Ls = (94.75, 113.7, 132.65, 151.6), L_ref = 189.5, ahead = 1),
    # set 6: the L values of set 1 times 1.4/1.1 (smallest angle 1.1°), W as for set 5 (W₁ = 0.163); 601 momenta
    6 => (L_A = 84.41, candidates = (0.25, 0.30, 0.35, 0.40), W_ref = 0.48, Ls = (60.30, 72.35, 84.41, 96.47), L_ref = 120.59, Nq = 120),
)
const runs = joinpath(here, "runs"); mkpath(runs)
logio = open(joinpath(here, "linecuts.log"), "a")
say(x...) = (println(logio, x...); flush(logio))

for set in (isempty(ARGS) ? (1, 2, 5) : parse.(Int, ARGS))
    p = PLAN[set]
    θ = triple_parameters(set)[1]
    stack = Stack(1.42 * √3, θ)
    model = Model(stack; CUTOFF...)
    B_H = spectral_bound(model, p.W_ref)[1]
    s = 0.95 / B_H
    P = round(Int, 4 / (s * ε))
    kernel = Gaussian(ε)
    say("=== set ", set, " θ = ", θ, ": B_H = ", B_H, " eV, s = ", s, ", P = ", P, " (P s ε = ", P * s * ε, "), ", time())
    # (1) W
    dW = joinpath(runs, @sprintf("choose_W_set%d_L%.3f_P%d", set, p.L_A, P))
    resW = joinpath(dW, "result.txt")
    if !isfile(resW)
        open(joinpath(runs, @sprintf("choose_W_set%d.log", set)), "a") do io
            choose_W(; set, L = p.L_A, P, candidates = p.candidates, W_ref = p.W_ref, directory = dW, log = io, kernel, ahead = get(p, :ahead, 3))
        end
    end
    res = Dict(first(split(l)) => parse(Float64, last(split(l))) for l in eachline(resW))
    W, floor = res["chosen_W"], res["floor"]
    say("set ", set, ": chosen W = ", W, ", floor = ", floor)
    # (2) L
    fL = joinpath(runs, @sprintf("sweep_L_set%d_W%.3f_P%d.txt", set, W, P))
    if !isfile(fL)
        r = open(joinpath(runs, @sprintf("sweep_L_set%d.log", set)), "a") do io
            sweep_L(; set, W, Ls = p.Ls, L_ref = p.L_ref, P, B_H, log = io, kernel, ahead = get(p, :ahead, 3))
        end
        worst = vec(maximum(r.difference; dims = 2))
        k = findfirst(≤(floor), worst)
        L = k === nothing ? r.Ls[end] : r.Ls[k]
        open(fL, "w") do io
            for (Lᵢ, d) in zip(r.Ls, worst); println(io, "L ", Lᵢ, " worst ", d); end
            println(io, "chosen_L ", L, k === nothing ? " (none at the floor; largest)" : "")
        end
    end
    L = parse(Float64, split(last(filter(l -> startswith(l, "chosen_L"), readlines(fL))))[2])
    say("set ", set, ": chosen L = ", L)
    # (3), (4) line cuts
    Nq = get(p, :Nq, 60)                       # steps per segment; folders of Nq ≠ 60 end in _Nq<Nq>
    for (name, continuum) in (("tb", nothing), ("continuum", true))
        d = joinpath(runs, @sprintf("linecut_set%d_%s_W%.3f_L%.3f_P%d", set, name, W, L, P) * (Nq == 60 ? "" : "_Nq$Nq"))
        open(d * ".log", "a") do io
            t = @elapsed linecut_gpu(; set, P, Nq, directory = d, W, L, B_H, precision = ComplexF32, drop = 1e-5,
                log = io, continuum, consumers = 1)
            say("set ", set, " ", name, " line cut done in ", round(t, digits = 1), " s")
        end
    end
end
say("all done ", time())
