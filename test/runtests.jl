using UnrelaxedTTG
using LinearAlgebra, Printf, Random, SparseArrays, StaticArrays, Test
using SpecialFunctions: besselix

const U = UnrelaxedTTG

# The GPU test set at the end runs only if CUDA.jl is in the active environment and a device is
# usable. CUDA.jl is not a test dependency, so `Pkg.test` skips it; to run it, start this file in
# an environment that has UnrelaxedTTG, CUDA, StaticArrays and SpecialFunctions (the last two as
# direct dependencies).
const HAS_CUDA = Base.find_package("CUDA") !== nothing
HAS_CUDA && @eval using CUDA

Random.seed!(20261111)
const stack = Stack(1.42 * √3, (-1.4, 0.0, 2.8))
const model = Model(stack; τ = 8.5, δ = 6.5, parameters = FANG_KAXIRAS)     # the references below are Fang–Kaxiras

"""All labels of ℒ*(L) (a finite set), as a `Window` built from an explicit list."""
function all_labels(stack, q, L)
    reach = ceil(Int, L / stack.σ)
    labels = Label[]
    range = [SVector(a, b) for a in -reach:reach for b in -reach:reach]
    for t in 1:3, x in range, y in range
        label = Label(t, x, y)
        U.label_size(stack, label) < L && push!(labels, label)
    end
    sort!(labels)
    near = ntuple(t -> nearest_dirac(stack, t, q), 3)
    return Window(stack, U.Vec2{Float64}(q), SVector(Inf, Inf, Inf), SVector(L, L, L) .* 1.0,
        SVector(near[1][1], near[2][1], near[3][1]), SVector(near[1][2], near[2][2], near[3][2]), labels)
end

@testset "UnrelaxedTTG" begin

@testset "geometry (Section 2)" begin
    for j in 1:3
        @test stack.B[j]' * stack.A[j] ≈ 2π * I
        @test abs(det(stack.B[j])) ≈ stack.Γ
        @test norm(stack.K[j]) ≈ 4π / (3 * 1.42 * √3) ≈ stack.Knorm
        @test stack.τ[j] ≈ stack.A[j] * SVector(1 / 3, 1 / 3)
        @test minimum(svdvals(Matrix(stack.B[j]))) ≈ stack.σ
    end
    @test others(1) == (2, 3) && others(2) == (1, 3) && others(3) == (1, 2)
    for (j, t) in ((1, 2), (2, 3), (1, 3))
        @test dirac_separation(stack, j, t) ≈ norm(stack.K[j] - stack.K[t])     # eq. (4.11)
    end
    for t in 1:3, _ in 1:20
        γ = stack.B[t] * SVector(rand(-3:3), rand(-3:3))
        ζ = 0.3 * stack.Knorm * rand() * normalize(randn(SVector{2,Float64}))
        K̃, valley = nearest_dirac(stack, t, stack.K[t] + γ + ζ)
        @test K̃ ≈ stack.K[t] + γ && valley == 1
        K̃, valley = nearest_dirac(stack, t, stack.K′[t] + γ + ζ)
        @test K̃ ≈ stack.K′[t] + γ && valley == -1
        # restricted to one valley: the nearest point of that valley
        K̃, valley = nearest_dirac(stack, t, stack.K[t] + γ + ζ; valley = -1)
        @test valley == -1 && norm(K̃ - (stack.K[t] + γ + ζ)) ≈
              minimum(norm(stack.K′[t] + stack.B[t] * SVector(a, b) - (stack.K[t] + γ + ζ)) for a in -6:6, b in -6:6)
        @test nearest_dirac(stack, t, stack.K[t] + γ + ζ; valley = 1) == nearest_dirac(stack, t, stack.K[t] + γ + ζ)
    end
    @test_throws ArgumentError nearest_dirac(stack, 1, stack.K[1]; valley = 0)
    lower, upper = connectedness_range(stack, 2)
    β₁₂, β₂₃ = dirac_separation(stack, 2, 1), dirac_separation(stack, 2, 3)
    @test lower ≈ β₁₂ + √3 / 2 * β₂₃
    @test upper ≈ stack.Knorm / 2
end

@testset "quadrature and cutoff (eq. (4.4))" begin
    x, w = gauss_legendre(12)
    @test sum(w) ≈ 2
    @test sum(w .* x .^ 22) ≈ 2 / 23
    p, v = polar_quadrature(40, 64, 3.0)
    @test sum(v) ≈ π * 9
    @test sum(i -> v[i] * exp(-sum(abs2, p[i])), eachindex(p)) ≈ π * (1 - exp(-9))
    τ, δ = 8.5, 6.5
    @test momentum_cutoff(τ - δ, τ, δ) == 1 && momentum_cutoff(0.0, τ, δ) == 1
    @test momentum_cutoff(τ, τ, δ) == 0 && momentum_cutoff(9.0, τ, δ) == 0
    @test momentum_cutoff(τ - δ / 2, τ, δ) ≈ 1 / 2
    r = range(τ - δ, τ; length = 200)
    @test issorted(momentum_cutoff.(r, τ, δ); rev = true)
    @test all(i -> momentum_cutoff(r[i], τ, δ) + momentum_cutoff(2τ - δ - r[i], τ, δ) ≈ 1, eachindex(r))
end

@testset "intralayer Bloch matrix (eq. (2.4), Appendix F)" begin
    @test dirac_energy(Shells(1.42 * √3; table = :I)) ≈ 0.00274 atol = 1e-12
    @test dirac_energy(Shells(1.42 * √3; table = :II)) ≈ 0.00317 atol = 1e-12
    @test model.E_D ≈ 0.00274 atol = 1e-12
    # Float32: the same shells (rounding moves equal distances apart by ~1e-6 a; before 0.7.1 the
    # shells were split and E_D came out as 1.20 meV)
    S₆₄, S₃₂ = Shells(1.42 * √3), Shells(Float32(1.42 * √3))
    @test length(S₃₂.dA) == length(S₆₄.dA) && length(S₃₂.dB) == length(S₆₄.dB)
    @test length(S₃₂.rA) == length(S₆₄.rA) && length(S₃₂.rB) == length(S₆₄.rB)
    @test maximum(abs, S₃₂.dA - S₆₄.dA) < 1e-5 && maximum(abs, S₃₂.dB - S₆₄.dB) < 1e-5
    @test dirac_energy(S₃₂) ≈ dirac_energy(S₆₄) rtol = 1e-3
    for t in 1:3
        @test norm(bloch(model.shells, stack, t, stack.K[t]; E_D = model.E_D)) < 1e-13        # Dirac point
        @test norm(bloch(model.shells, stack, t, stack.K′[t]; E_D = model.E_D)) < 1e-13
        for _ in 1:5
            k = 4 * randn(SVector{2,Float64})
            h̃ = bloch(model.shells, stack, t, k; E_D = model.E_D)
            @test h̃ ≈ h̃'
            @test h̃ ≈ reference_bloch(model, t, k) atol = 1e-13
            # periodicity in the gauge of (2.4): h̃(k + G) = D* h̃(k) D, D = diag(1, e^{iG·τ_t})
            G = stack.B[t] * SVector(2, -1)
            D = Diagonal(SVector(1, cis(G ⋅ stack.τ[t])))
            @test bloch(model.shells, stack, t, k + G; E_D = model.E_D) ≈ D' * h̃ * D atol = 1e-12
            @test opnorm(Matrix(h̃)) ≤ intralayer_bound(model.shells; E_D = model.E_D)
        end
    end
    # Dirac cone: the eigenvalues of h̃(K + ζ) are ±v‖ζ‖ + O(‖ζ‖²), and v is the same in every direction.
    v = [eigvals(Hermitian(Matrix(bloch(model.shells, stack, 2, stack.K[2] + 1e-5 * SVector(cos(φ), sin(φ));
        E_D = model.E_D))))[2] / 1e-5 for φ in (0.0, 0.7, 2.1)]
    @test maximum(v) - minimum(v) < 1e-3 * v[1]
    @test 5 < v[1] < 7                                                    # ħv_F ≈ 5.5–6.5 eV Å for graphene
    @test @inferred(bloch(model.shells, stack, 1, stack.K[1]; E_D = model.E_D)) isa SMatrix{2,2,ComplexF64,4}
    φ₁, φ₂ = band_gap(model.shells, stack, 0.1), band_gap(model.shells, stack, 0.3)
    @test 0 < φ₁ < φ₂
end

@testset "interlayer hopping and its Fourier transform (eqs. (F.5)–(F.8), (2.10))" begin
    τ̂ = stack.τ̂
    for (j, k) in ((1, 2), (2, 3)), α in 1:2, β in 1:2, _ in 1:5
        x = 3 * randn(SVector{2,Float64})
        h = interlayer_hopping(x, FANG_KAXIRAS, stack.a, τ̂[j], τ̂[k], α, β)
        @test h ≈ interlayer_hopping(-x, FANG_KAXIRAS, stack.a, τ̂[k], τ̂[j], β, α)       # Assumption 2.6
        # the 120° rotations of the two lattices: for an untwisted pair h is invariant
        R₃ = rotation(120)
        @test interlayer_hopping(x, FANG_KAXIRAS, stack.a, τ̂[j], τ̂[j], α, β) ≈
              interlayer_hopping(R₃ * x, FANG_KAXIRAS, stack.a, τ̂[j], τ̂[j], α, β)
    end
    # AB stacking of an untwisted pair: the B atom of the lower layer sits under the A atom of the
    # upper one; h(0) = V₀(0) = t₀ for every sublattice pair.
    @test interlayer_hopping(zero(SVector{2,Float64}), FANG_KAXIRAS, stack.a, τ̂[1], τ̂[2], 1, 2) ≈ FANG_KAXIRAS.t₀
    for (j, k) in ((1, 2), (2, 3), (2, 1)), _ in 1:4
        ξ = 2.5 * randn(SVector{2,Float64})
        norm(ξ) < model.τ || continue
        ĥ = fourier_hopping(model.ĥ, ξ, τ̂[j], τ̂[k])
        @test ĥ ≈ reference_fourier_hopping(model, j, k, ξ) atol = 1e-12
        @test fourier_hopping(model.ĥ, ξ, τ̂[k], τ̂[j]) ≈ ĥ' atol = 1e-15                # Hermiticity of (3.5)
    end
    # Hankel table against direct quadrature
    s, w = gauss_legendre(800)
    r = @. 8 * stack.a * (s + 1) / 2
    for ρ in (0.0, 0.37, 1.7031, 5.2, 8.5)
        direct = sum(i -> 4 * stack.a * w[i] * r[i] * U.radial(FANG_KAXIRAS, r[i] / stack.a)[1] *
                          U.besselj(0, ρ * r[i]), eachindex(r))
        @test hankel(model.ĥ, ρ)[1] ≈ direct atol = 1e-13
    end
    @test_throws DomainError hankel(model.ĥ, 8.6)
    # Interlayer coupling at the Dirac point, w = |Γ*| ĥ(K): about 0.11 eV for these parameters
    # (Fang & Kaxiras 2016), equal for AA and AB up to the twist.
    w_K = stack.Γ * fourier_hopping(model.ĥ, stack.K[1], τ̂[1], τ̂[2])
    @test 0.10 < abs(w_K[1, 1]) < 0.12
    @test abs(abs(w_K[1, 2]) - abs(w_K[1, 1])) < 0.01
    @test @inferred(fourier_hopping(model.ĥ, stack.K[1], τ̂[1], τ̂[2])) isa SMatrix{2,2,ComplexF64,4}
    @test (@allocated fourier_hopping(model.ĥ, stack.K[1], τ̂[1], τ̂[2])) == 0
end

@testset "analytic refit of the interlayer hopping (note of 17 November 2026)" begin
    p = ANALYTIC_REFIT
    a = stack.a
    @test interlayer_model(:fang_kaxiras) === FANG_KAXIRAS
    @test DEFAULT_INTERLAYER === :analytic_refit_6_7
    @test Model(stack; τ = 8.5, δ = 6.5).interlayer === ANALYTIC_REFIT_6_7          # the default model
    @test interlayer_model(:analytic_refit) === ANALYTIC_REFIT
    @test_throws ArgumentError interlayer_model(:pathak)
    @test_throws ArgumentError Model(stack; τ = 8.5, δ = 6.5, parameters = FANG_KAXIRAS, interlayer = :analytic_refit)
    @test model.interlayer === FANG_KAXIRAS                                   # the default is unchanged
    refit = Model(stack; τ = 8.5, δ = 6.5, interlayer = :analytic_refit)
    @test refit.interlayer === ANALYTIC_REFIT
    @test Model(stack; τ = 8.5, δ = 6.5, parameters = ANALYTIC_REFIT).ĥ.c == refit.ĥ.c
    # Radial functions against the monomial form of the note (Section 2), and V₀ unchanged
    for r in (0.0, 0.1, 0.225, 0.466, 0.8, 1.3, 2.0)
        V₀, V₃, V₆ = U.radial(p, r)
        @test V₀ == U.radial(FANG_KAXIRAS, r)[1]
        @test V₃ ≈ r^3 * exp(-3.12975r^2) * (-0.2148834 - 0.29767616r^2 - 0.19725258r^4) atol = 1e-9
        @test V₆ ≈ r^6 * exp(-1.99975r^2) * (-0.027578054 + 0.016869835r^2 - 0.022436102r^4 + 0.0049982958r^6) atol = 1e-9
    end
    # Laguerre sums against the explicit sum L_j^{(m)}(x) = Σ_k (−1)^k C(j+m, j−k) x^k/k!
    for m in (3, 6), x in (0.0, 0.7, 3.1, 11.0)
        v = (0.3, -1.1, 0.25, 0.7, -0.05)
        explicit = sum(v[j+1] * sum((-1)^k * binomial(j + m, j - k) * x^k / factorial(k) for k in 0:j) for j in 0:4)
        @test U.laguerre_sum(v, m, x) ≈ explicit rtol = 1e-13
    end
    # Smooth at the origin: Ṽ₃(r)/r³ and Ṽ₆(r)/r⁶ have finite limits (the p₀ of the note)
    @test U.radial(p, 1e-3)[2] / 1e-9 ≈ -0.2148834 rtol = 1e-5
    @test U.radial(p, 1e-2)[3] / 1e-12 ≈ -0.027578054 rtol = 1e-3
    # Largest changes of the radial functions (Table 1 of the note): 0.329 and 0.0613 meV
    r = range(0, 6; length = 60001)
    d₃ = maximum(x -> abs(U.radial(p, x)[2] - U.radial(FANG_KAXIRAS, x)[2]), r)
    d₆ = maximum(x -> abs(U.radial(p, x)[3] - U.radial(FANG_KAXIRAS, x)[3]), r)
    @test 3.28e-4 < d₃ < 3.30e-4
    @test 6.10e-5 < d₆ < 6.16e-5
    # Closed-form Hankel transforms against Gauss–Legendre quadrature of the radial functions
    s, w = gauss_legendre(800)
    x = @. 8a * (s + 1) / 2
    for ρ in (0.0, 0.37, 1.7031, 3.0, 5.2, 8.5)
        exact = closed_form_hankel(p, a, ρ)
        for (i, n) in ((2, 3), (3, 6))
            direct = sum(q -> 4a * w[q] * x[q] * U.radial(p, x[q] / a)[i] * U.besselj(n, ρ * x[q]), eachindex(x))
            @test exact[i-1] ≈ direct atol = 1e-14
        end
        @test collect(hankel(refit.ĥ, ρ)[2:3]) ≈ collect(exact) atol = 1e-13      # Chebyshev table, tolerance 1e-13
        @test hankel(refit.ĥ, ρ)[1] ≈ hankel(model.ĥ, ρ)[1] atol = 1e-15        # same V₀
    end
    @test closed_form_hankel(FANG_KAXIRAS, a, 1.0) === nothing
    # Gaussian decay: the transforms at aρ ≈ 30 are below 10⁻²⁵ eV Å², those of Fang–Kaxiras ~10⁻⁷
    @test maximum(abs, closed_form_hankel(p, a, 12.0)) < 1e-25
    # Symmetries and the transform of the hopping itself (2D quadrature, without Hankel transforms)
    τ̂ = stack.τ̂
    for (j, k) in ((1, 2), (2, 3)), α in 1:2, β in 1:2, _ in 1:3
        y = 3 * randn(SVector{2,Float64})
        @test interlayer_hopping(y, p, a, τ̂[j], τ̂[k], α, β) ≈ interlayer_hopping(-y, p, a, τ̂[k], τ̂[j], β, α)
    end
    @test interlayer_hopping(zero(SVector{2,Float64}), p, a, τ̂[1], τ̂[2], 1, 2) ≈ p.t₀
    for (j, k) in ((1, 2), (2, 3), (2, 1)), _ in 1:3
        ξ = 2.5 * randn(SVector{2,Float64})
        norm(ξ) < refit.τ || continue
        ĥ = fourier_hopping(refit.ĥ, ξ, τ̂[j], τ̂[k])
        @test ĥ ≈ reference_fourier_hopping(refit, j, k, ξ) atol = 1e-12
        @test fourier_hopping(refit.ĥ, ξ, τ̂[k], τ̂[j]) ≈ ĥ' atol = 1e-15
    end
    # Coupling at the Dirac point: 104.01 meV (Fang–Kaxiras) against 103.95 meV (refit)
    w_FK = stack.Γ * fourier_hopping(model.ĥ, stack.K[1], τ̂[1], τ̂[2])
    w_R = stack.Γ * fourier_hopping(refit.ĥ, stack.K[1], τ̂[1], τ̂[2])
    @test maximum(abs, w_R - w_FK) < 2e-4
    @test (@allocated fourier_hopping(refit.ĥ, stack.K[1], τ̂[1], τ̂[2])) == 0
    # The truncated Hamiltonians differ only in the interlayer blocks, by about a meV
    q = stack.K[2] + SVector(0.01, 0.02)
    window = Window(stack, q, 0.2, 3.5)
    H, H_R = hamiltonian(model, window), hamiltonian(refit, window)
    @test H_R == H_R'
    @test norm(Matrix(H_R) - reference_hamiltonian(refit, window; quadrature = (nᵣ = 200, n_φ = 360))) < 1e-11
    D = Matrix(H_R - H)
    for (s, x) in enumerate(window.labels)                                    # intralayer blocks equal
        o = collect(orbitals(s))
        @test all(iszero, D[o, o])
    end
    @test 1e-4 < opnorm(D) < 3e-3
end

@testset "analytic refit of orders (6, 7) (report of 18 November 2026, Section 3)" begin
    p = ANALYTIC_REFIT_6_7
    a = stack.a
    @test interlayer_model(:analytic_refit_6_7) === p
    @test length(p.v₃) == 7 && length(p.v₆) == 8
    refit = Model(stack; τ = 8.5, δ = 6.5, interlayer = :analytic_refit_6_7)
    # radial functions and transforms against an independent SciPy evaluation (higher_order/round67.py)
    for (r, v) in ((0.1, -0.0002484642360801281), (0.5, -0.017160951889482474), (1.0, -0.031049200964120695), (2.0, -0.00012982491482208656))
        @test U.radial(p, r)[2] ≈ v rtol = 1e-12
    end
    for (r, v) in ((0.1, -5.0790966774961756e-08), (0.5, -0.0002844709240055337), (1.0, -0.003806476447416805), (2.0, 1.824369876837811e-05))
        @test U.radial(p, r)[3] ≈ v rtol = 1e-12
    end
    for ((ϱ, h₃), (_, h₆)) in zip(((1.0, -0.0005866786118088399), (4.1887902047863905, -0.007330017444538056), (8.0, -1.3963987758233018e-05), (15.0, -7.973723266454001e-06)), ((1.0, 1.2077172579806074e-06), (4.1887902047863905, -0.0013873455375576892), (8.0, 1.7243892718959015e-05), (15.0, -1.6212154326128062e-06)))
        exact = closed_form_hankel(p, a, ϱ / a) ./ a^2
        @test exact[1] ≈ h₃ atol = 1e-16
        @test exact[2] ≈ h₆ atol = 1e-16
    end
    # largest changes of the radial functions: 0.158 and 0.0288 meV
    r = range(0, 6; length = 60001)
    d₃ = maximum(x -> abs(U.radial(p, x)[2] - U.radial(FANG_KAXIRAS, x)[2]), r)
    d₆ = maximum(x -> abs(U.radial(p, x)[3] - U.radial(FANG_KAXIRAS, x)[3]), r)
    @test 1.57e-4 < d₃ < 1.59e-4
    @test 2.87e-5 < d₆ < 2.90e-5
    # closed form against quadrature and against the table
    s, w = gauss_legendre(800)
    x = @. 8a * (s + 1) / 2
    for ρ in (0.0, 0.37, 1.7031, 3.0, 5.2, 8.5)
        exact = closed_form_hankel(p, a, ρ)
        for (i, n) in ((2, 3), (3, 6))
            direct = sum(q -> 4a * w[q] * x[q] * U.radial(p, x[q] / a)[i] * U.besselj(n, ρ * x[q]), eachindex(x))
            @test exact[i-1] ≈ direct atol = 1e-14
        end
        @test collect(hankel(refit.ĥ, ρ)[2:3]) ≈ collect(exact) atol = 1e-13
    end
    # closer to Fang–Kaxiras than the refit of orders (2, 3): Hamiltonian difference on a small window
    q = stack.K[2] + SVector(0.01, 0.02)
    window = Window(stack, q, 0.2, 3.5)
    H = hamiltonian(model, window)
    D₆₇ = opnorm(Matrix(hamiltonian(refit, window) - H))
    D₂₃ = opnorm(Matrix(hamiltonian(Model(stack; τ = 8.5, δ = 6.5, interlayer = :analytic_refit), window) - H))
    @test D₆₇ < D₂₃ / 5
end

@testset "windows (eqs. (4.7), (4.8), (4.27); Theorem 4.3)" begin
    q = stack.K[2] + SVector(0.011, -0.007)
    W, L = (0.25, 0.3, 0.27), (9.0, 8.0, 10.0)
    window = Window(stack, q, W, L)
    @test issorted(window.labels) && allunique(window.labels)
    @test length(window) == sum(length, window.layers)
    # membership by brute force over a box of integer coordinates
    reach = ceil(Int, 10.0 / stack.σ)
    box = [SVector(a, b) for a in -reach:reach for b in -reach:reach]
    for t in 1:3
        k, l = others(t)
        expected = Label[]
        for x in box
            norm(stack.B[k] * x) < L[t] || continue
            for y in box
                norm(stack.B[l] * y) < L[t] || continue
                label = Label(t, x, y)
                norm(momentum(stack, q, label) - window.K̃[t] - stack.B[t] * (x + y)) < W[t] && push!(expected, label)
            end
        end
        @test sort!(expected) == window.labels[window.layers[t]]
    end
    for (s, x) in enumerate(window.labels)
        @test window.ζ[s] ≈ shifted_momentum(stack, q, window.K̃, x)
        @test window.index[x] == s
    end
    @test all(t -> zero_label(window, t) > 0, 1:3)
    far = Window(stack, stack.K[2] + SVector(0.2, 0.0), 0.15, 6.0)       # ‖q − K̃_t‖ ≥ W for every layer
    @test all(t -> zero_label(far, t) == 0, 1:3)
    @test length(far) > 0                                                 # the windows are still built
    @test_throws ArgumentError Window(stack, q, 0.9, 5.0)
    @test_throws ArgumentError Window(stack, q, 0.3, Inf)
    # two layers with the same lattice: not incommensurate, refused for either pair (m5)
    @test_throws ArgumentError Window(Stack(1.42 * √3, (0.0, 0.0, 1.4)), stack.K[2], 0.2, 5.0)
    @test_throws ArgumentError Window(Stack(1.42 * √3, (-1.4, 0.0, 0.0)), stack.K[2], 0.2, 5.0)
    # Theorem 4.3(b): for W in the connectedness range the breadth-first search returns the window
    for t in 1:3, shift in (SVector(0.0, 0.0), SVector(0.03, 0.05), SVector(-0.1, 0.02))
        lower, upper = connectedness_range(stack, t)
        Wₜ = 1.05 * lower
        qₜ = stack.K[t] + shift
        found = search_window(stack, qₜ, Wₜ, t; L = 30.0)
        direct = Window(stack, qₜ, Wₜ, 30.0)
        @test found == direct.labels[direct.layers[t]]
        # the same after a shift of q by a reciprocal vector of layer t (the test is ℛ*_t-periodic)
        @test search_window(stack, qₜ + stack.B[t] * SVector(1, -2), Wₜ, t; L = 30.0) == found
    end
end

@testset "truncated Hamiltonian (Definition 3.3)" begin
    q = stack.K[2] + SVector(0.01, 0.02)
    window = Window(stack, q, 0.2, 3.5)
    H = @inferred hamiltonian(model, window)
    @test H == H'
    @test @inferred(Window(stack, q, 0.2, 3.5)) isa Window{Float64}
    @test @inferred(interlayer_row_sum(model, 2, q)) isa SVector{2,Float64}
    @test size(H, 1) == dimension(window) == 2length(window)
    Href = reference_hamiltonian(model, window; quadrature = (nᵣ = 200, n_φ = 360))
    @test norm(Matrix(H) - Href) < 1e-11
    @test norm(Href - Href') < 1e-12
    @test count(!iszero, Href) == count(!iszero, Matrix(H))
    # nested windows: the truncation to a smaller (W, L) is a principal submatrix (`restrict`)
    for q′ in (q, stack.K[1] + SVector(-0.03, 0.01), stack.K[3] + SVector(0.25, -0.1))
        big = Window(stack, q′, 0.25, 4.0)
        H_big = hamiltonian(model, big)
        for (W, L) in ((0.25, 4.0), (0.2, 4.0), (0.25, 3.0), (0.12, 2.5), ((0.2, 0.15, 0.25), (3.5, 4.0, 2.0)))
            small = Window(stack, q′, W, L)
            H′, present, n = restrict(stack, big, H_big, W, L)
            @test n == length(small)
            @test H′ == hamiltonian(model, small)
            @test present == [o for t in 1:3 for o in orbitals(zero_label(small, t)) if zero_label(small, t) > 0]
        end
        @test_throws ArgumentError restrict(stack, big, H_big, 0.3, 4.0)
    end
    # `hamiltonian` computes each interlayer block from its lower layer; the blocks computed
    # from the two ends agree (Hermiticity of (3.5))
    for (s, x) in enumerate(window.labels)
        U.neighbours(model, q, x) do y, block
            s′ = get(window.index, y, 0)
            s′ == 0 && return
            @test Matrix(H[collect(orbitals(s)), collect(orbitals(s′))]) ≈ block atol = 1e-14
        end
    end
    # `hamiltonian` looks a label up before it evaluates its block; assembling from `neighbours`,
    # which evaluates every candidate, gives the same matrix entry for entry
    Is, Js, Vs = Int[], Int[], ComplexF64[]
    for (s, x) in enumerate(window.labels)
        h̃ = bloch(model.shells, stack, x.layer, momentum(stack, q, x); E_D = model.E_D)
        for β in 1:2, α in 1:2
            push!(Is, 2s - 2 + α); push!(Js, 2s - 2 + β); push!(Vs, h̃[α, β])
        end
        U.neighbours(model, q, x; upper = true) do y, block
            s′ = get(window.index, y, 0)
            s′ == 0 && return
            for β in 1:2, α in 1:2
                push!(Is, 2s - 2 + α); push!(Js, 2s′ - 2 + β); push!(Vs, block[α, β])
                push!(Is, 2s′ - 2 + β); push!(Js, 2s - 2 + α); push!(Vs, conj(block[α, β]))
            end
        end
    end
    @test sparse(Is, Js, Vs, size(H)...) == H
    # the candidates of a label are the labels of its nonzero blocks and of the blocks that vanish
    x = window.labels[1]
    all_candidates, nonzero = Label[], Label[]
    U.candidates((y, b, p, G′ₐ, φ_b) -> push!(all_candidates, y), model, q, x)
    U.neighbours((y, block) -> push!(nonzero, y), model, q, x)
    @test allunique(all_candidates) && nonzero ⊆ all_candidates && !isempty(nonzero)
    # the diagonal blocks are the Bloch matrices at k_x
    for s in (1, length(window) ÷ 2, length(window))
        x = window.labels[s]
        @test Matrix(H[collect(orbitals(s)), collect(orbitals(s))]) ≈
              bloch(model.shells, stack, x.layer, momentum(stack, q, x); E_D = model.E_D)
    end
    # layers 1 and 3 are not coupled, and the spectator coordinate is conserved
    rows, columns, _ = findnz(H)
    for (r, c) in zip(rows, columns)
        x, y = window.labels[(r+1)÷2], window.labels[(c+1)÷2]
        x == y && continue
        @test (x.layer, y.layer) in ((1, 2), (2, 1), (2, 3), (3, 2))
        l = U.third(x.layer, y.layer)
        @test x.m[l] == y.m[l]
    end
    # time reversal: the window at −q is the negated window and Ĥ_{−q}[−x, −y] = conj Ĥ_q[x, y]
    reversed = Window(stack, -q, 0.2, 3.5)
    negate(x) = Label(x.layer, -x.m)
    @test reversed.labels == sort(negate.(window.labels))
    @test reversed.valley == -window.valley
    # by default each layer uses its own nearest Dirac point; with `valley`, the nearest point of that valley
    @test all(t -> window.K̃[t] == nearest_dirac(stack, t, q)[1] && window.valley[t] == nearest_dirac(stack, t, q)[2], 1:3)
    for v in (1, -1)
        w = Window(stack, q, 0.2, 3.5; valley = v)
        @test w.valley == SVector(v, v, v)
        @test all(t -> w.K̃[t] == nearest_dirac(stack, t, q; valley = v)[1], 1:3)
    end
    @test all(==(window.valley[1]), window.valley)       # q is near K_2: the three nearest points share a valley
    @test Window(stack, q, 0.2, 3.5; valley = window.valley[1]).labels == window.labels
    order = reduce(vcat, [collect(orbitals(reversed.index[negate(x)])) for x in window.labels])
    @test hamiltonian(model, reversed)[order, order] ≈ conj(H) atol = 1e-13
    # covariance (the shift identity behind Proposition 4.10): moving q by G_k = B_k m and
    # relabelling G_k → G_k − B_k m in the labels of layers j and l gives a unitarily equivalent
    # matrix, so the diagonal moments at x_m = ((B_k m, 0), jα) equal those of the zero label at
    # q + B_k m. The relabelled window is passed explicitly, so the identity is exact at finite L.
    let j = 1, k = 2, m = SVector(1, -1), P = 24
        wide = Window(stack, stack.K[1] + SVector(0.004, 0.006), 0.2, 6.0)
        x_m = Label(j, setindex(zero(SVector{3,SVector{2,Int}}), m, k))
        @test haskey(wide.index, x_m)
        q′ = wide.q + stack.B[k] * m
        moved = sort([x.layer == k ? x : Label(x.layer, setindex(x.m, x.m[k] - m, k)) for x in wide.labels])
        near = ntuple(t -> nearest_dirac(stack, t, q′), 3)
        shifted = Window(stack, q′, wide.W, wide.L, SVector(near[1][1], near[2][1], near[3][1]),
            SVector(near[1][2], near[2][2], near[3][2]), moved)
        @test maximum(norm, shifted.ζ) < 0.2 + 1e-12            # the relabelled set is the window at q′
        @test Set(norm.(shifted.ζ) .|> (z -> round(z; digits = 9))) == Set(norm.(wide.ζ) .|> (z -> round(z; digits = 9)))
        scale = 0.95 / spectral_bound(model)[1]
        μ = chebyshev_moments(scale * hamiltonian(model, wide), collect(orbitals(wide.index[x_m])), P)
        μ′ = chebyshev_moments(scale * hamiltonian(model, shifted), collect(orbitals(zero_label(shifted, j))), P)
        @test μ ≈ μ′ atol = 1e-12
    end
    # the regularization (2.13) damps the interlayer entries and leaves the intralayer blocks
    damped = hamiltonian(Model(stack; τ = 8.5, δ = 6.5, ς = 0.3, parameters = FANG_KAXIRAS), window)
    offdiagonal(A) = A - blockdiag((A[2s-1:2s, 2s-1:2s] for s in 1:length(window))...)
    @test norm(offdiagonal(damped)) < norm(offdiagonal(H))
    @test norm((damped - offdiagonal(damped)) - (H - offdiagonal(H))) == 0
    # spectral bounds
    B_H, 𝔍 = spectral_bound(model)
    big = hamiltonian(model, Window(stack, q, 0.45, 12.0))
    @test U.row_sum_norm(big) ≤ B_H
    @test opnorm(Matrix(H)) ≤ U.row_sum_norm(H) + 1e-12
    @test U.row_sum_norm(big) ≤ spectral_bound(model, 0.45)[1] ≤ B_H
    for a in 1:3, _ in 1:10
        @test maximum(interlayer_row_sum(model, a, 5 * randn(SVector{2,Float64}))) ≤ 𝔍
    end
end

@testset "cutoff of the manuscript" begin
    @test CUTOFF == (τ = 8.5, δ = 1.0)
    @test momentum_cutoff(sqrt(19) * stack.Knorm, CUTOFF.τ, CUTOFF.δ) == 1       # shells up to √19 ‖K‖₂ in full
    @test Model(stack; CUTOFF...).δ == 1.0
end

@testset "continuum model (Appendix G)" begin
    st = stack
    cm = ContinuumModel(st; ω₀ = 0.07, ω₁ = 0.11)
    @test ContinuumModel(st).ω₀ == ContinuumModel(st).ω₁ == 0.104          # the fitted default
    @test cm.v_F ≈ dirac_velocity(Shells(st.a), st)
    @test 5.0 < cm.v_F < 6.0
    @test tunnelling(cm, 1) ≈ [0.07 0.11; 0.11 0.07]
    @test tunnelling(cm, 2)[1, 2] ≈ 0.11 * cis(-2π / 3) && tunnelling(cm, 2)[2, 1] ≈ 0.11 * cis(2π / 3)
    win = Window(st, st.K[2], 0.25, 12.0)
    H = hamiltonian(cm, win)
    @test H == H'
    B_H, 𝔍 = spectral_bound(cm, 0.25)
    @test opnorm(H, Inf) ≤ B_H
    # ω = 0: every label is a Dirac cone at its shifted momentum ζ(x)
    H0 = hamiltonian(ContinuumModel(st; ω₀ = 0, ω₁ = 0), win)
    e0 = sort(eigvals(Hermitian(Matrix(H0))))
    @test e0 ≈ sort([σ * cm.v_F * norm(ζ) for ζ in win.ζ for σ in (-1, 1)]) atol = 1e-10
    # every coupling is a momentum transfer q⁽ⁿ⁾: ζ(y) − ζ(x) ∈ {q⁽¹⁾, q⁽²⁾, q⁽³⁾}
    I, J, _ = findnz(H)
    ok = true
    for (i, j) in zip(I, J)
        s, s′ = (i + 1) ÷ 2, (j + 1) ÷ 2
        a, b = win.labels[s].layer, win.labels[s′].layer
        b == a + 1 || continue
        q₁ = st.K[a] - st.K[b]
        d = win.ζ[s′] - win.ζ[s]
        ok &= minimum(norm(d - r * q₁) for r in (rotation(0.0), rotation(-120.0), rotation(120.0))) < 1e-9
    end
    @test ok
    # at weak coupling the model equals the first-order Taylor expansion of the tight-binding model
    # (intralayer blocks linearized at each label's Dirac point, interlayer ĥ(p) frozen at ‖p‖₂ = ‖K‖₂,
    # only the three shortest p), up to the anisotropy of the intralayer model
    # `modulus` > 0 scales every interlayer block to entries of that modulus
    function taylor(window, c; dk = 1e-6, model = model, modulus = 0.0)
        q = window.q; n = dimension(window)
        I, J, V = Int[], Int[], ComplexF64[]
        for (s, x) in enumerate(window.labels)
            t = x.layer; ζ = window.ζ[s]; K_D = U.momentum(st, q, x) - ζ
            h(k) = bloch(model.shells, st, t, k; E_D = model.E_D)
            hx = (h(K_D + U.Vec2(dk, 0.0)) - h(K_D - U.Vec2(dk, 0.0))) / (2dk)
            hy = (h(K_D + U.Vec2(0.0, dk)) - h(K_D - U.Vec2(0.0, dk))) / (2dk)
            blk = h(K_D) + hx * ζ[1] + hy * ζ[2]
            for β in 1:2, α in 1:2; push!(I, 2s - 2 + α); push!(J, 2s - 2 + β); push!(V, blk[α, β]); end
            U.candidates(model, q, x; upper = true) do y, b, p, G′ₐ, φ_b
                norm(p) < 2.5 || return
                s′ = get(window.index, y, 0); s′ == 0 && return
                blk = c * U.coupling(model, t, b, st.Knorm * p / norm(p), G′ₐ, φ_b)
                modulus > 0 && (blk = blk .* (modulus / abs(blk[1, 1])))
                for β in 1:2, α in 1:2
                    push!(I, 2s - 2 + α); push!(J, 2s′ - 2 + β); push!(V, blk[α, β])
                    push!(I, 2s′ - 2 + β); push!(J, 2s - 2 + α); push!(V, conj(blk[α, β]))
                end
            end
        end
        return sparse(I, J, V, n, n)
    end
    # At a tenth of the coupling the model follows that expansion on the whole spectrum of a window (eigenvalues in
    # increasing order), within the size of the threefold term of the interlayer hopping, which the continuum model
    # does not have; its mirror image E ↦ −E (the sign of the Dirac block until version 0.8) does not.
    # The twelve eigenvalues nearest to zero, which this test compared until version 0.8, do not decide between the
    # two: which of two eigenvalues near ±E is the twelfth depends on terms below 1 meV.
    spectrum(H) = eigvals(Hermitian(Matrix(H)))
    w = abs(interlayer_entry(model, 1, 2, st.K[1])[1, 1])
    for q in (st.K[1], st.K[2])
        wq = Window(st, q, 0.25, 12.0)
        reference = spectrum(taylor(wq, 0.1))
        uncoupled = spectrum(taylor(wq, 0.0))
        continuum = spectrum(hamiltonian(ContinuumModel(st; ω₀ = 0.1w, ω₁ = 0.1w), wq))
        @test maximum(abs.(reference - uncoupled)) > 3e-3           # the coupling moves the levels by more than 3 meV
        @test maximum(abs.(reference - continuum)) < 1.5e-3         # the continuum model follows within 1.5 meV
        @test maximum(abs.(reference + reverse(continuum))) > 5e-3  # its mirror image does not
    end
    # at full coupling: without the threefold term Ṽ₃ the first-shell blocks of the tight-binding model are real;
    # scaled to the modulus ω₀ = ω₁ = 0.104 eV, its first-order Taylor expansion has the spectrum and the momentum
    # LDoS of the continuum model, and not the mirrored spectrum
    r = ANALYTIC_REFIT_6_7
    real_shell = Model(st; τ = 8.5, δ = 6.5, parameters = AnalyticRefit(r.t₀, r.ξ₀, r.κ₀, r.β₃, map(zero, r.v₃), r.β₆, r.v₆))
    @test maximum(abs ∘ imag, interlayer_entry(real_shell, 1, 2, st.K[1])) < 1e-12
    @test maximum(abs ∘ imag, interlayer_entry(model, 1, 2, st.K[1])) > 1e-3
    for q in (st.K[1], st.K[2] + U.Vec2(0.013, 0.021))
        wq = Window(st, q, 0.20, 8.0)
        c = [o for t in 1:3 for o in orbitals(zero_label(wq, t))]
        T₀ = eigen(Hermitian(Matrix(taylor(wq, 1.0; model = real_shell, modulus = 0.104))))
        C = eigen(Hermitian(Matrix(hamiltonian(ContinuumModel(st), wq))))
        @test maximum(abs.(T₀.values - C.values)) < 1e-7
        @test maximum(abs.(T₀.values + reverse(C.values))) > 1e-3           # not the mirrored spectrum
        density(F) = [sum(sum(abs2, view(F.vectors, c, n)) * exp(-(E - F.values[n])^2 / (2 * 0.003^2)) for n in eachindex(F.values)) for E in -0.2:0.002:0.2]
        @test density(T₀) ≈ density(C) rtol = 1e-5
    end
    # a window whose Dirac points are not K_t is refused
    far = Window(st, st.K′[2], 0.25, 12.0)
    @test_throws ArgumentError hamiltonian(cm, far)
end

@testset "kernel polynomial method (Section 4.5)" begin
    g = jackson(50)
    @test g[1] ≈ 1
    @test all(>(0), g) && issorted(g[2:end]; rev = true)
    # (4.34) is twice the usual Jackson factor for n ≥ 1
    usual(n, P) = ((P - n + 1) * cos(π * n / (P + 1)) + sin(π * n / (P + 1)) * cot(π / (P + 1))) / (P + 1)
    @test g ≈ [(n == 0 ? 1 : 2) * usual(n, 50) for n in 0:49]
    A = Hermitian(randn(ComplexF64, 60, 60))
    s = 0.95 / opnorm(A)
    Ã = sparse(s * A)
    for P in (1, 2, 3, 4, 7, 64, 65)
        @test chebyshev_moments(Ã, [1, 5, 9], P) ≈ reference_moments(Ã, [1, 5, 9], P) atol = 1e-11
    end
    # moments against T_n(λ) from the eigendecomposition
    decomposition = eigen(Hermitian(Matrix(Ã)))
    exact = [sum(abs2.(decomposition.vectors[7, :]) .* cos.(n .* acos.(decomposition.values))) for n in 0:39]
    @test chebyshev_moments(Ã, [7], 40) ≈ exact atol = 1e-11
    # normalisation: ∫ δ^P_KPM dE = 1 per start orbital, and positivity (Jackson kernel)
    P = 300
    μ = chebyshev_moments(Ã, [7], P)
    θ = [π * (i - 1 / 2) / 4000 for i in 1:4000]                       # Chebyshev–Gauss rule in x = sE
    ρ = kpm_density(μ, s, cos.(θ) ./ s; kernel = Jackson())
    @test sum(ρ .* sin.(θ)) * π / 4000 / s ≈ 1 atol = 1e-10
    @test minimum(ρ) > -1e-12
    # against the Gaussian-broadened density at the nominal resolution ε_P = π/(sP)
    E = range(-0.6 / s, 0.6 / s; length = 41)
    ε = kpm_resolution(s, P)
    @test norm(kpm_density(μ, s, E; kernel = Jackson()) - gaussian_density(A, 7, E, ε)) < 0.1 * norm(gaussian_density(A, 7, E, ε))
    @test_throws DomainError kpm_density(μ, s, [1.01 / s]; kernel = Jackson())
    @test_throws DomainError kpm_density(μ, s, [NaN]; kernel = Jackson())
    @test_throws DomainError kpm_density(μ, s, [NaN])
    @test_throws DomainError kpm_density(μ, s, [NaN]; kernel = Gaussian(0.1 / s))
    @test_throws ArgumentError kpm_density(Float64[], s, [0.0]; kernel = Gaussian(0.1 / s))
    @test_throws ArgumentError kpm_density(Float64[], s, [0.0]; kernel = DeltaChebyshev(0.1 / s, 2))
    @test_throws ErrorException U.scaled(sparse(Matrix(A)), s, 0.1)
end

@testset "delta-Chebyshev kernel (arXiv:2512.03149; SIAM Rev. 63 (2021) 489, Section 5)" begin
    # poles (5.8) and the Vandermonde system (5.7) of Colbrook, Horning, Townsend
    for m in 1:8
        K = DeltaChebyshev(0.1, m)
        @test K.z == [complex(2l / (m + 1) - 1, 1.0) for l in 1:m]
        @test maximum(j -> abs(sum(K.w .* K.z .^ j) - (j == 0)), 0:m-1) < 1e-11 * sum(abs, K.w)
        @test K.w ≈ conj.(reverse(K.w))                                  # α_{m+1−j} = conj(α_j)
    end
    # the residues of Table 5.1 (loc. cit.)
    table = Dict(2 => [(1 + 3im) / 2], 3 => [-2 + im, 5], 4 => [(-39 - 65im) / 24, (17 + 85im) / 8],
        5 => [(15 - 10im) / 4, (-39 + 13im) / 2, 65 / 2],
        6 => [(725 + 1015im) / 192, (-2775 - 6475im) / 192, (1073 + 7511im) / 96])
    for (m, α) in table
        @test DeltaChebyshev(1.0, m).w[1:cld(m, 2)] ≈ α rtol = 1e-12
    end
    # m = 1 is the Lorentzian
    @test DeltaChebyshev(0.3, 1)(0.2, -0.5) ≈ 0.3 / (π * (0.7^2 + 0.3^2))
    # K_η(E, x) = η⁻¹ K((E − x)/η)
    @test DeltaChebyshev(0.05, 6)(0.31, 0.2) ≈ DeltaChebyshev(1.0, 6)(0.11 / 0.05, 0.0) / 0.05
    # the numerators N_m of Table 5.1: π K(u) ∏_l |u − z_l|² = N_m(u)
    numerator = Dict(1 => u -> 1.0, 2 => u -> 20 / 9, 3 => u -> -5 / 4 * u^2 + 65 / 16,
        4 => u -> -3536 / 625 * u^2 + 21216 / 3125, 5 => u -> 130 / 81 * u^4 - 12350 / 729 * u^2 + 70720 / 6561,
        6 => u -> 1287600 / 117649 * u^4 - 34336000 / 823543 * u^2 + 667835200 / 40353607)
    # kernel of order m (Definition 5.1): ∫K = 1 and ∫K(u) uʲ du = 0 for 0 < j < m, by the midpoint
    # rule in u = tan t (the integrand is a smooth π-periodic function of t). The integrals use the
    # quotient form, because the sum over the poles cancels to K(u) = O(|u|^{−(m+1)}) for large |u|:
    # its rounding error is of the size ε ∑_l |w_l| (ε = 2⁻⁵², not relative to K(u)).
    t = [π * (i - 1 / 2) / 4000 - π / 2 for i in 1:4000]
    for m in 1:6
        K = DeltaChebyshev(1.0, m)
        quotient(u) = numerator[m](u) / (π * prod(z -> abs2(u - z), K.z))
        @test all(u -> isapprox(K(u, 0.0), quotient(u); atol = 1e-14 * sum(abs, K.w)), -6:0.37:6)
        for j in 0:m-1
            integral = sum(tᵢ -> quotient(tan(tᵢ)) * tan(tᵢ)^j / cos(tᵢ)^2, t) * π / 4000
            @test integral ≈ (j == 0) atol = 1e-9
        end
    end
    @test minimum(u -> DeltaChebyshev(1.0, 2)(u, 0.0), -20:0.01:20) > 0
    @test all(m -> minimum(u -> DeltaChebyshev(1.0, m)(u, 0.0), -20:0.01:20) < 0, 3:6)
    @test_throws ArgumentError DeltaChebyshev(0.0, 4)
    @test_throws ArgumentError DeltaChebyshev(0.1, 0)

    # one eigenvalue x₀/s: μ_n = T_n(x₀), and the series must give K_η(E, x₀/s) up to the terms left out
    s = 0.23
    for m in (1, 2, 4, 6), (η, P) in ((0.2, 400), (0.05, 1200), (0.05, 300))
        K = DeltaChebyshev(η, m)
        E = range(-1.2 / s, 1.2 / s; length = 61)                         # |sE| > 1 is allowed
        b = truncation_bound(K, s, E, P)
        for x₀ in (-0.999, -0.4, 0.0, 0.77, 1.0)
            μ = [cos(n * acos(x₀)) for n in 0:P-1]
            error = abs.(kpm_density(μ, s, E; kernel = K) .- K.(E, x₀ / s))
            @test all(error .≤ b .+ 1e-11 * sum(abs, K.w) / η)
        end
        P == 300 || @test maximum(b) < 1e-3 * K(0.0, 0.0)                 # here the bound is small …
        P == 300 && @test maximum(b) > 1e-3 * K(0.0, 0.0)                 # … and here it reports too few moments
    end
    @test truncation_bound(DeltaChebyshev(0.05, 6), s, 0.1, 500) ≈ truncation_bound(DeltaChebyshev(0.05, 6), s, [0.1], 500)[1]

    # a Hermitian matrix: against the kernel applied to the eigenvalues
    A = Hermitian(randn(ComplexF64, 60, 60))
    s = 0.95 / opnorm(A)
    decomposition = eigen(A)
    weight = abs2.(decomposition.vectors[7, :]) .+ abs2.(decomposition.vectors[12, :])
    P = 3000
    μ = chebyshev_moments(sparse(s * A), [7, 12], P)
    E = range(-1 / s, 1 / s; length = 101)
    for m in (2, 6)
        K = DeltaChebyshev(0.012 / s, m)
        exact = [sum(weight .* K.(Eᵢ, decomposition.values)) for Eᵢ in E]
        ρ = kpm_density(μ, s, E; kernel = K)
        @test maximum(abs, ρ - exact) ≤ 2 * maximum(truncation_bound(K, s, E, P)) + 1e-9 * maximum(abs, exact)
        @test maximum(truncation_bound(K, s, E, P)) < 1e-8 * maximum(abs, exact)
        @test kpm_density!(zeros(101), μ, s, E; kernel = K) == ρ
    end
    @test kpm_density(μ, s, E[2:end-1]; kernel = Gaussian(4 / (s * P))) == kpm_density(μ, s, E[2:end-1])   # the default kernel
    @test kpm_resolution(s, P, Jackson()) == kpm_resolution(s, P) == π / (s * P)
    @test kpm_resolution(s, P, DeltaChebyshev(0.004, 6)) == 0.004

    # order of convergence at a smooth point: the semicircle density (2/π)√(1 − x²) has the moments
    # μ_0 = 1, μ_2 = −1/2 and μ_n = 0 otherwise, so the series is exact from three moments
    μ = [1.0, 0.0, -0.5]
    semicircle(x) = 2 * sqrt(1 - x^2) / π
    for m in 1:6
        error(η) = abs(kpm_density(μ, 1.0, [0.3]; kernel = DeltaChebyshev(η, m))[1] - semicircle(0.3))
        order = log2(error(0.04) / error(0.02))
        @test m - 0.5 < order < m + 1.5
    end
    # the Jackson kernel on the same density: second order in 1/P
    jackson_error(P) = abs(kpm_density([μ; zeros(P - 3)], 1.0, [0.3]; kernel = Jackson())[1] - semicircle(0.3))
    @test 1.5 < log2(jackson_error(200) / jackson_error(400)) < 2.5
end

@testset "Gaussian kernel (KPM error note of 16 November 2026, Section 4)" begin
    K = Gaussian(0.004)
    @test K(0.3, 0.3) ≈ 1 / (0.004 * sqrt(2π))
    @test K(0.31, 0.3) ≈ exp(-0.01^2 / (2 * 0.004^2)) / (0.004 * sqrt(2π))
    @test_throws ArgumentError Gaussian(0.0)
    @test_throws ArgumentError Gaussian(-1e-3)
    @test sprint(show, K) == "Gaussian(0.004)"
    @test kpm_resolution(0.23, 4000, K) == 0.004

    # the coefficients themselves: μ = e_n gives c̃_n(E). At E = 0 (Lemma 4(b)) c_{2k+1}(0) = 0 and
    # c_{2k}(0) = (2 − δ_{k0}) (−1)^k e^{−z} I_k(z)/(ε√(2π)) with z = 1/(4s²ε²); e^{−z} I_k(z) = besselix(k, z).
    s, P = 0.23, 400
    for sε in (π / P, 4 / P, 8 / P)
        ε = sε / s
        z = 1 / (4 * s^2 * ε^2)
        exact(n) = isodd(n) ? 0.0 : (n == 0 ? 1 : 2) * (-1)^(n ÷ 2) * besselix(n ÷ 2, z) / (ε * sqrt(2π))
        computed = [kpm_density(Float64.(0:P-1 .== n), s, [0.0]; kernel = Gaussian(ε))[1] for n in 0:P-1]
        @test maximum(abs, computed - exact.(0:P-1)) ≤ 1e-12 / ε
    end

    # against the coefficients from a direct cosine sum at M = 16P nodes, at energies away from 0
    # (tests the restriction of the nodes to |E − x_j/s| ≤ 40ε)
    ε = 4 / (s * P)
    E = [-3.9, -1.3, -0.2, 0.0371, 0.9, 2.5, 4.3, 5.0] ./ s .* 0.2       # includes |sE| near and beyond 1
    M = 16P
    θ = [π * (j + 1 / 2) / M for j in 0:M-1]
    for Eᵢ in E, n in (0, 1, 7, 150, P - 1)
        direct = (n == 0 ? 1 : 2) / M * sum(Gaussian(ε)(Eᵢ, cos(θⱼ) / s) * cos(n * θⱼ) for θⱼ in θ)
        computed = kpm_density(Float64.(0:P-1 .== n), s, [Eᵢ]; kernel = Gaussian(ε))[1]
        @test abs(computed - direct) ≤ 1e-12 / ε
    end

    # one eigenvalue x₀/s: μ_n = T_n(x₀), and the density must be δ_ε(E − x₀/s) up to the bound
    for (sε, P) in ((π / 400, 400), (4 / 400, 400), (6 / 1000, 1000), (1 / 300, 300))
        K = Gaussian(sε / s)
        E = range(-1.2 / s, 1.2 / s; length = 241)
        b = truncation_bound(K, s, E, P)
        outside = [abs(s * Eᵢ) ≥ 1 for Eᵢ in E]                           # (not s .* E: a range rounds differently)
        @test all(isinf, b[outside]) && all(isfinite, b[.!outside])
        for x₀ in (-1.0, -0.999, -0.4, 0.0, 0.0123, 0.77, 1.0)
            μ = [cos(n * acos(x₀)) for n in 0:P-1]
            error = abs.(kpm_density(μ, s, E; kernel = K) .- K.(E, x₀ / s))
            @test all(error .≤ b .+ 1e-11 / K.ε)
        end
    end
    # the bound is small at P sε = 6 and reports too few moments at P sε = 1
    @test maximum(truncation_bound(Gaussian(6 / (1000s)), s, range(-0.5 / s, 0.5 / s; length = 11), 1000)) <
          1e-7 * Gaussian(1.0)(0.0, 0.0) / (6 / (1000s))
    @test minimum(truncation_bound(Gaussian(1 / (300s)), s, range(-0.5 / s, 0.5 / s; length = 11), 300)) >
          0.1 * Gaussian(1 / (300s))(0.0, 0.0)
    @test truncation_bound(Gaussian(0.01), s, 0.1, 500) ≈ truncation_bound(Gaussian(0.01), s, [0.1], 500)[1]
    @test_throws ArgumentError truncation_bound(Gaussian(0.01), s, 0.1, 0)

    # Proposition 5 at the values of Table 2 of the note (s = 0.2321/eV, E = 0.2 eV, P = 4000)
    s₂ = 0.2321
    for (Psε, R) in ((π, 0.506), (4, 1.5e-2), (5, 1.0e-4), (6, 2.9e-7), (7, 3.3e-10))
        @test U.gaussian_tail_bound(s₂, Psε / (4000s₂), 0.2, 4000) ≈ R rtol = 0.04
    end
    @test U.gaussian_tail_bound(s₂, 0.004, 1 / s₂, 4000) == Inf
    # the bound for fewer moments is used once P s²ε² is large (the tail decreases with P)
    ε = 0.5 / s₂
    @test truncation_bound(Gaussian(ε), s₂, 0.0, 10^4) ≤ 2 * U.gaussian_tail_bound(s₂, ε, 0.0, floor(Int, 1.09 / (s₂ * ε)^2))
    @test isfinite(truncation_bound(Gaussian(ε), s₂, 0.0, 10^4))
    @test isfinite(truncation_bound(Gaussian(0.004), s₂, 0.0, 10^9))       # cosh and sinh overflow at P = 10⁹
    @test U.gaussian_tail_bound(s₂, 0.004, 0.0, 10^9) == Inf

    # a Hermitian matrix: against the Gaussian density from the eigendecomposition
    A = Hermitian(randn(ComplexF64, 60, 60))
    s = 0.95 / opnorm(A)
    P = 600
    μ = chebyshev_moments(sparse(s * A), [7, 12], P)
    E = range(-1 / s, 1 / s; length = 101)
    for Psε in (π, 4, 6)
        K = Gaussian(Psε / (s * P))
        exact = gaussian_density(A, 7, E, K.ε) + gaussian_density(A, 12, E, K.ε)
        ρ = kpm_density(μ, s, E; kernel = K)
        @test all(abs.(ρ - exact) .≤ 2 .* truncation_bound(K, s, E, P) .+ 1e-9 * maximum(abs, exact))
        @test kpm_density!(zeros(101), μ, s, E; kernel = K) == ρ
    end
    @test maximum(abs, kpm_density(μ, s, E; kernel = Gaussian(6 / (s * P))) -
                       (gaussian_density(A, 7, E, 6 / (s * P)) + gaussian_density(A, 12, E, 6 / (s * P)))) <
          1e-6 * maximum(gaussian_density(A, 7, E, 6 / (s * P)))
    # energies far outside the spectrum: zero
    @test all(iszero, kpm_density(μ, s, [-3 / s, 3 / s]; kernel = Gaussian(0.01 / s)))
end

@testset "momentum LDoS (eq. (4.36), convention (4.10))" begin
    E = range(-0.4, 0.4; length = 81)
    q = [stack.K[2] + SVector(0.01, 0.02), stack.K[2] + SVector(0.3, 0.0), stack.K[1]]
    W, L, P = 0.2, 6.0, 256
    result = momentum_ldos(model, q, E; W, L, P, kernel = Jackson())
    @test size(result.ldos) == (3, 81)
    @test result.present == [3, 0, 3]                 # ‖K₁ − K₃‖ = 0.125 < W
    @test all(iszero, result.ldos[2, :])              # no zero label in the window: zero by (4.10)
    @test all(>(0), result.ldos[1, :])
    # the same number from dense eigenvalues
    window = Window(stack, q[1], W, L)
    H = hamiltonian(model, window)
    start = [o for t in 1:3 for o in orbitals(zero_label(window, t))]
    μ = reference_moments(result.s * H, start, P)
    @test result.μ[1, :] ≈ μ atol = 1e-10
    @test result.ldos[1, :] ≈ kpm_density(μ, result.s, E; kernel = Jackson()) / 6
    # the average is over the zero-label orbitals present in the window
    partial = momentum_ldos(model, [stack.K[1]], E; W = 0.05, L, P = 64)
    @test 1 ≤ partial.present[1] ≤ 3
    @test partial.ldos[1, :] ≈ kpm_density(partial.μ[1, :], partial.s, E) / (2partial.present[1])
    dense = sum(o -> gaussian_density(H, o, E, result.resolution), start) / 6
    @test norm(result.ldos[1, :] - dense) < 0.1 * norm(dense)
    @test result.resolution ≈ π / (result.s * P)
    @test result.kernel === Jackson()
    # the same moments with the delta-Chebyshev kernel
    K = DeltaChebyshev(0.15, 4)
    high = momentum_ldos(model, q, E; W, L, P, kernel = K)
    @test high.μ == result.μ && high.kernel === K && high.resolution == 0.15
    @test high.ldos[1, :] ≈ kpm_density(μ, result.s, E; kernel = K) / 6
    @test all(iszero, high.ldos[2, :])
    decomposition = eigen(Hermitian(Matrix(H)))
    weight = vec(sum(abs2, view(decomposition.vectors, start, :); dims = 1))
    exact = [sum(weight .* K.(Eᵢ, decomposition.values)) for Eᵢ in E] / 6
    @test maximum(abs, high.ldos[1, :] - exact) ≤ maximum(truncation_bound(K, result.s, E, P)) + 1e-9
    # the same moments with the Gaussian kernel, against the Gaussian LDoS from the eigenvalues
    G = Gaussian(5 / (result.s * P))
    gauss = momentum_ldos(model, q, E; W, L, P, kernel = G)
    @test gauss.μ == result.μ && gauss.kernel === G && gauss.resolution == G.ε
    @test gauss.ldos[1, :] ≈ kpm_density(μ, result.s, E; kernel = G) / 6
    @test all(iszero, gauss.ldos[2, :])
    exact = sum(o -> gaussian_density(H, o, E, G.ε), start) / 6
    @test maximum(abs, gauss.ldos[1, :] - exact) ≤ maximum(truncation_bound(G, result.s, E, P)) + 1e-9
    # energies with |sE| ≥ 1: refused for Jackson, allowed for the other kernels (their densities are defined there)
    beyond = [0.0, 1.2 / result.s]
    @test_throws DomainError momentum_ldos(model, q[1:1], beyond; W, L, P = 16, kernel = Jackson())
    @test isfinite(momentum_ldos(model, q[1:1], beyond; W, L, P = 16).ldos[1, 2])           # the default kernel
    @test momentum_ldos(model, q[1:1], beyond; W, L, P = 16, kernel = G).ldos[1, 2] ≈ 0 atol = 1e-12
    @test isfinite(momentum_ldos(model, q[1:1], beyond; W, L, P = 16, kernel = K).ldos[1, 2])
    path = linecut(stack, 4)
    @test length(path.q) == 21 && path.q[1] ≈ stack.K[1] && path.q[end] ≈ stack.K[3]
    @test path.q[5] ≈ stack.K[2] && path.q[17] ≈ stack.K[2]
    # Γ₁₂ is at distance ‖K₂ − K₁‖ from both corners (centre of the moiré hexagon)
    @test norm(path.q[9] - stack.K[1]) ≈ norm(path.q[9] - stack.K[2]) ≈ dirac_separation(stack, 1, 2)
end

@testset "density of states (Proposition 4.10, eq. (4.39); eq. (4.1))" begin
    E = range(-0.3, 0.3; length = 61)
    W, L = 0.2, 13.0
    short = @test_logs (:warn, r"outside") moire_dos(model, E; W, L = 5.0, N = 1, P = 8)
    @test sum(short.missing) > 0                          # centre labels outside ℒ*(L) are reported
    coarse = moire_dos(model, E; W, L, N = 2, P = 64, kernel = Jackson())
    fine = moire_dos(model, E; W, L, N = 6, P = 64, kernel = Jackson())
    @test sum(fine.missing) == 0
    @test fine.mass ≈ fine.disk_mass rtol = 0.02          # Riemann sum of the area of the disks
    @test abs(fine.mass - fine.disk_mass) ≤ abs(coarse.mass - coarse.disk_mass) + 1e-12
    @test fine.disk_mass ≈ 4π * 3 * W^2 / (6 * stack.Γ)
    @test all(>(0), fine.ρ)
    @test sum(fine.centres) * 2 == round(Int, sum(g -> sum(fine.point_moments[g][:, 1]), 1:6))
    # one sampling point by hand: layer 1, valley K, n = (1, 0)
    M, k = moire_cell(stack, 1)
    @test k == 2 && M ≈ stack.B[2] - stack.B[1]
    r = M * SVector(1, 0) / 6
    window = Window(stack, stack.K[1] + r, W, L)
    start = Int[]
    for (s, x) in enumerate(window.labels)
        x.layer == 1 && iszero(x.m[3]) && norm(window.ζ[s]) < W && append!(start, orbitals(s))
    end
    μ = reference_moments(fine.s * hamiltonian(model, window), start, 64)
    @test fine.point_moments[1][2, :] ≈ μ atol = 1e-10
    @test_throws ArgumentError moire_dos(model, E; W = 0.1, L, N = 2, P = 8)      # √3 β_jk > W
    @test moire_cell(stack, 2; layer2 = 3)[2] == 3
    grid = brillouin_dos(model, E; W, L, N = 6, P = 64, kernel = Jackson())
    @test grid.points == [2, 2, 2]                        # K_j and K′_j are grid points for 3 | N
    @test grid.mass ≈ 3 * 2 * 2 / (6 * 36)
    @test all(>(0), grid.ρ)
    # the same weighted moments with the delta-Chebyshev kernel
    K = DeltaChebyshev(0.3, 3)
    high = moire_dos(model, E; W, L, N = 2, P = 64, kernel = K)
    @test high.μ == coarse.μ && high.kernel === K && high.resolution == 0.3 && coarse.kernel === Jackson()
    @test high.ρ == kpm_density(coarse.μ, coarse.s, E; kernel = K)
    high = brillouin_dos(model, E; W, L, N = 6, P = 64, kernel = K)
    @test high.μ == grid.μ && high.ρ == kpm_density(grid.μ, grid.s, E; kernel = K)
    # and with the Gaussian kernel
    G = Gaussian(0.05)
    gauss = moire_dos(model, E; W, L, N = 2, P = 64, kernel = G)
    @test gauss.μ == coarse.μ && gauss.kernel === G && gauss.resolution == 0.05
    @test gauss.ρ == kpm_density(coarse.μ, coarse.s, E; kernel = G)
    # argument checks: an empty grid, an empty line cut, a scale s ≤ 0
    @test_throws ArgumentError brillouin_dos(model, E; W, L, N = 0, P = 8)
    @test_throws ArgumentError linecut(stack, 0)
    for K in (nothing, Jackson(), DeltaChebyshev(0.3, 3), Gaussian(0.05)), s in (0.0, -0.5)
        @test_throws ArgumentError kpm_density([1.0, 0.0], s, [0.0]; kernel = K)
    end
end

@testset "default kernel: the Gaussian δ_ε with ε = 4/(sP)" begin
    @test default_kernel(0.2, 500) === Gaussian(4 / (0.2 * 500))
    A = Hermitian(randn(ComplexF64, 60, 60))
    s = 0.95 / opnorm(A)
    P = 300
    μ = chebyshev_moments(sparse(s * A), [7], P)
    E = range(-0.6 / s, 0.6 / s; length = 41)
    G = default_kernel(s, P)
    @test kpm_density(μ, s, E) == kpm_density(μ, s, E; kernel = nothing) == kpm_density(μ, s, E; kernel = G)
    @test kpm_density!(zeros(41), μ, s, E) == kpm_density(μ, s, E; kernel = G)
    # ε follows the number of moments
    @test kpm_density(view(μ, 1:100), s, E) == kpm_density(μ[1:100], s, E; kernel = Gaussian(4 / (s * 100)))
    # against the Gaussian-broadened density from the eigenvalues, within the truncation bound
    exact = gaussian_density(A, 7, E, G.ε)
    b = maximum(truncation_bound(G, s, E, P))
    @test maximum(abs, kpm_density(μ, s, E) - exact) ≤ b + 1e-9 * maximum(exact)
    @test b < 1e-3 / (G.ε * sqrt(2π))                       # P sε = 4: small against the peak of δ_ε
    @test isfinite(kpm_density(μ, s, [1.01 / s])[1])       # defined for |sE| ≥ 1, where the Jackson density is refused
    # momentum LDoS
    E = range(-0.4, 0.4; length = 81)
    q = [stack.K[2] + SVector(0.01, 0.02)]
    W, L, P = 0.2, 6.0, 256
    result = momentum_ldos(model, q, E; W, L, P)
    G = Gaussian(4 / (result.s * P))
    @test result.kernel === G && result.resolution == G.ε
    explicit = momentum_ldos(model, q, E; W, L, P, kernel = G)
    @test result.ldos == explicit.ldos && result.μ == explicit.μ
    window = Window(stack, q[1], W, L)
    H = hamiltonian(model, window)
    start = [o for t in 1:3 for o in orbitals(zero_label(window, t))]
    exact = sum(o -> gaussian_density(H, o, E, G.ε), start) / 6
    @test maximum(abs, result.ldos[1, :] - exact) ≤ maximum(truncation_bound(G, result.s, E, P)) + 1e-9
    # densities of states
    E = range(-0.3, 0.3; length = 61)
    W, L = 0.2, 13.0
    dos = moire_dos(model, E; W, L, N = 2, P = 64)
    @test dos.kernel === Gaussian(4 / (dos.s * 64)) && dos.resolution == dos.kernel.ε
    @test dos.ρ == kpm_density(dos.μ, dos.s, E) == moire_dos(model, E; W, L, N = 2, P = 64, kernel = dos.kernel).ρ
    grid = brillouin_dos(model, E; W, L, N = 6, P = 64)
    @test grid.kernel === Gaussian(4 / (grid.s * 64)) && grid.resolution == grid.kernel.ε
    @test grid.ρ == kpm_density(grid.μ, grid.s, E; kernel = grid.kernel)
end

@testset "a posteriori bounds (Lemma 4.4, Remark 4.5, Lemma C.4)" begin
    # Finite test problem: the L-truncated operator on all of ℒ*(L), which is a finite matrix,
    # is the reference; X is the window of radius W inside it.
    q = stack.K[2] + SVector(0.01, 0.02)
    L, W = 3.5, 0.2
    full = all_labels(stack, q, L)
    window = Window(stack, q, W, L)
    @test issubset(window.labels, full.labels) && length(full) > length(window)
    H_full, H_X = hamiltonian(model, full), hamiltonian(model, window)
    inside = [full.index[x] for x in window.labels]
    X = reduce(vcat, [collect(orbitals(s)) for s in inside])
    @test H_full[X, X] ≈ H_X                                       # 𝖧_X is the restriction
    outside = boundary(model, window; L)
    @test all(y -> haskey(full.index, y) && !haskey(window.index, y), outside.labels)
    O = reduce(vcat, [collect(orbitals(full.index[y])) for y in outside.labels])
    @test H_full[O, X] ≈ outside.𝔥                                  # 𝔥_{OX}
    rest = setdiff(1:size(H_full, 1), X, O)
    @test norm(H_full[rest, X]) == 0                                # O holds every label coupled to X
    Σ, ε, η = (-0.2, 0.2), 0.08, 0.4
    E = range(Σ[1], Σ[2]; length = 41)
    for t in 1:3
        o_X = orbitals(zero_label(window, t))[1]
        o_full = orbitals(zero_label(full, t))[1]
        difference = maximum(abs, gaussian_density(H_full, o_full, E, ε) - gaussian_density(H_X, o_X, E, ε))
        bound, flux = flux_bound(model, window, o_X; Σ, ε, η, outside)
        @test difference ≤ bound
        # resolvent form of Lemma C.4 at one point of the contour
        z = complex(0.05, ε)
        Δ = inv(z * I - Matrix(H_full))[o_full, o_full] - inv(z * I - Matrix(H_X))[o_X, o_X]
        @test abs(Δ) ≤ flux * (1 + 1e-9)
    end
    𝔟, g₀ = transfer_norm(model, window, 0.05; Σ, ε, η, outside, layers = 2)
    @test 𝔟 > 0 && g₀ ≥ 0
    # (4.22) needs the zero labels in the core: at r = 0.05 the zero label of layer 3 lies outside
    @test norm(window.ζ[zero_label(window, 3)]) > 0.05
    @test_throws ArgumentError transfer_norm(model, window, 0.05; Σ, ε, η, outside)
    @test_throws ArgumentError transfer_norm(model, window, 0.05; Σ, ε, η, outside, layers = 3)
    o_X, o_full = orbitals(zero_label(window, 2))[1], orbitals(zero_label(full, 2))[1]
    difference = maximum(abs, gaussian_density(H_full, o_full, E, ε) - gaussian_density(H_X, o_X, E, ε))
    @test difference ≤ posteriori_bound(𝔟, ε, η)                    # eq. (4.22)
    # with the whole window as core, 𝔟 = ‖𝔥_{OX}‖₂
    @test transfer_norm(model, window, 1.0; Σ, ε, η, outside)[1] ≈ opnorm(Matrix(outside.𝔥))
    # bracket (4.21): a start orbital far from the Dirac points has little weight in Σ
    W₀ = 0.12
    s_far = findfirst(s -> norm(window.ζ[s]) > 0.19, eachindex(window.labels))
    orbital = orbitals(s_far)[1]
    𝔰, g = escape_norm(model, window, W₀, orbital; Σ, ε, η)
    @test maximum(gaussian_density(H_X, orbital, E, ε)) ≤ bracket_bound(𝔰, g, ε, η)
    @test_throws ArgumentError escape_norm(model, window, W₀, orbitals(zero_label(window, 2))[1]; Σ, ε, η)
end

@testset "angle sets and output folders of the drivers" begin
    @test triple_parameters(1) == ((-1.4, 0.0, 2.8), 0.4742, 19.40)
    @test triple_parameters(4) == ((-1.39, 0.0, 2.8), 0.4744, 19.555)
    @test triple_parameters(5) == ((-0.7, 0.0, 1.4), 0.3972, 32.51)
    @test triple_parameters(6) == ((-1.1, 0.0, 1.1), 0.4008, 20.88)
    @test length(ANGLE_SETS) == 6
    @test_throws ArgumentError triple_parameters(0)
    @test_throws ArgumentError triple_parameters(7)
    # rule (5.5), L = W / min|θ_j| with the angle in radians, for the six sets
    for (θ, W, L) in triple_parameters.(1:6)
        @test L ≈ W / deg2rad(minimum(abs, filter(!iszero, collect(θ)))) rtol = 2e-3
    end
    mktempdir() do directory
        folder = joinpath(directory, "run")
        meta = "theta -1.4 0.0 2.8\nW 0.4742\nP 100\n"
        @test read(claim_directory(folder, meta; lock = false), String) == meta
        # no moments yet: another description takes the folder over
        other = "theta -1.4 0.0 2.8\nW 0.4\nP 200\n"
        claim_directory(folder, other; lock = false)
        @test read(joinpath(folder, "meta.txt"), String) == other
        # with moments: the same description is accepted (line endings are not compared), another is refused
        write(joinpath(folder, "mu_0001.bin"), zeros(200))
        claim_directory(folder, other; lock = false)
        claim_directory(folder, replace(other, "\n" => "\r\n"); lock = false)
        claim_directory(folder, other; lock = false)
        refusal = try claim_directory(folder, meta; lock = false); nothing catch e; e end
        @test refusal isa ArgumentError && occursin("P, W", refusal.msg)
        @test read(joinpath(folder, "meta.txt"), String) == other          # nothing was written
        # moments without meta.txt cannot be attributed
        rm(joinpath(folder, "meta.txt"))
        @test_throws ArgumentError claim_directory(folder, other; lock = false)
        # meta.txt is not written again when it is unchanged, and never through a left-over temporary file
        fresh = joinpath(directory, "fresh")
        claim_directory(fresh, meta; lock = false)
        written = mtime(joinpath(fresh, "meta.txt"))
        sleep(0.05)
        claim_directory(fresh, meta; lock = false)
        @test mtime(joinpath(fresh, "meta.txt")) == written
        @test readdir(fresh) == ["meta.txt"]
    end
    # the lock of an output folder
    mktempdir() do directory
        folder = joinpath(directory, "run")
        lock = joinpath(folder, ".lock")
        @test lock_directory(folder) == abspath(lock) && isdir(lock)
        @test occursin("pid $(getpid())", read(joinpath(lock, "owner"), String))
        refusal = try lock_directory(folder); nothing catch e; e end          # a second run is refused
        @test refusal isa ArgumentError && occursin("this Julia session", refusal.msg)
        @test_throws ArgumentError claim_directory(folder, "a 1\n")
        unlock_directory(folder)
        @test !isdir(lock)
        unlock_directory(folder)                                              # not held: nothing happens
        # claim_directory takes the lock, and releases it when it refuses the folder
        claim_directory(folder, "a 1\n")
        @test isdir(lock)
        unlock_directory(folder)
        write(joinpath(folder, "mu_0001.bin"), ones(2))
        @test_throws ArgumentError claim_directory(folder, "a 2\n")
        @test !isdir(lock)
        # a lock left by a process of this computer that has ended is taken over
        process = run(`$(Base.julia_cmd()) --startup-file=no -e "sleep(0.5)"`; wait = false)
        pid = getpid(process)
        wait(process)
        @test !UnrelaxedTTG.process_running(pid) && UnrelaxedTTG.process_running(getpid())
        mkdir(lock); write(joinpath(lock, "owner"), "pid $pid host $(gethostname()) time 0\n")
        @test lock_directory(folder) == abspath(lock)
        @test occursin("pid $(getpid())", read(joinpath(lock, "owner"), String))
        unlock_directory(folder)
        # a lock of another computer, or without an owner, is not
        mkdir(lock); write(joinpath(lock, "owner"), "pid $pid host another-computer time 0\n")
        refusal = try lock_directory(folder); nothing catch e; e end
        @test refusal isa ArgumentError && occursin("another-computer", refusal.msg) && occursin(".lock", refusal.msg)
        rm(joinpath(lock, "owner"))
        refusal = try lock_directory(folder); nothing catch e; e end
        @test refusal isa ArgumentError && occursin("unknown run", refusal.msg)
        rm(lock; recursive = true)
    end
end

@testset "driver helpers: moment files, run_jobs, command-line arguments (examples/)" begin
    mktempdir() do directory
        file = joinpath(directory, "mu_0001.bin")
        @test !moments_complete(file, 4)
        μ = [1.0, 0.5, -0.25, 0.125]
        @test write_moments(file, μ) == file
        @test moments_complete(file, 4) && !moments_complete(file, 5)
        @test read!(file, zeros(4)) == μ
        @test readdir(directory) == ["mu_0001.bin"]                       # no temporary file is left
        write(file, μ[1:2])                                               # cut short, e.g. by a power failure
        @test !moments_complete(file, 4)
        write(file, UInt8[])                                              # empty
        @test !moments_complete(file, 4)
        write(file, zeros(4))                                             # full size but zeros (power failure after the rename)
        @test !moments_complete(file, 4)
        @test write_moments(file, μ) == file && moments_complete(file, 4)  # an existing file is replaced
        @test readdir(directory) == ["mu_0001.bin"]
        # claim_directory: the refusal names the keys that differ, or the order
        folder = joinpath(directory, "run")
        claim_directory(folder, "a 1\nb 2\n"; lock = false)
        write_moments(joinpath(folder, "mu_0001.bin"), μ)
        refusal = try claim_directory(folder, "b 2\na 1\n"; lock = false); nothing catch e; e end
        @test refusal isa ArgumentError && occursin("another order", refusal.msg)
        refusal = try claim_directory(folder, "a 1\nb 2\nc 3\n"; lock = false); nothing catch e; e end
        @test refusal isa ArgumentError && occursin("(differing in meta.txt: c)", refusal.msg)
        refusal = try claim_directory(folder, "a 1\nb 3\n"; lock = false); nothing catch e; e end
        @test refusal isa ArgumentError && occursin("(differing in meta.txt: b)", refusal.msg)
    end
    # run_jobs: all jobs, the time budget, and the stop at the first error
    seen = Threads.Atomic{Int}(0)
    @test run_jobs(_ -> Threads.atomic_add!(seen, 1), 1:20) == 20 && seen[] == 20
    @test run_jobs(_ -> error("never called"), 1:5; budget = 0) == 0
    @test run_jobs(_ -> nothing, Int[]) == 0
    started = Threads.Atomic{Int}(0)
    failure = try
        redirect_stderr(devnull) do
            run_jobs(1:200) do i
                Threads.atomic_add!(started, 1)
                i == 1 && error("job 1 fails")
                sleep(0.01)
            end
        end
        nothing
    catch e
        e
    end
    @test failure isa CapturedException && occursin("job 1 fails", sprint(showerror, failure))
    @test started[] < 200                                               # later jobs were not started
    # the jobs are handed out one at a time: two long jobs at the front run on different tasks
    if Threads.threadpoolsize() ≥ 2
        runner = Vector{UInt}(undef, 16)
        @test run_jobs(1:16) do i
            runner[i] = objectid(current_task())
            sleep(i ≤ 2 ? 0.3 : 0.01)
        end == 16
        @test runner[1] != runner[2]
    end
    # command-line arguments and meta lines of the drivers
    include(joinpath(@__DIR__, "..", "examples", "kernel_argument.jl"))
    arguments = ["8000", "eta=0.02", "20", "m=4"]
    K = Base.invokelatest(kernel_argument!, arguments)
    @test K isa DeltaChebyshev && K.η == 0.02 && length(K.z) == 4 && arguments == ["8000", "20"]
    @test Base.invokelatest(kernel_argument!, ["1"]) === nothing                  # the default kernel, ε = 4/(sP)
    arguments = ["8000", "jackson", "20"]
    @test Base.invokelatest(kernel_argument!, arguments) isa Jackson && arguments == ["8000", "20"]
    @test_throws ArgumentError Base.invokelatest(kernel_argument!, ["jackson", "gauss=0.01"])
    @test Base.invokelatest(kernel_text, nothing, 0.2, 500) == Base.invokelatest(kernel_text, Gaussian(0.04), 0.2, 500)
    @test Base.invokelatest(kernel_argument!, ["gauss=0.01"]) == Gaussian(0.01)
    @test_throws ArgumentError Base.invokelatest(kernel_argument!, ["m=4"])
    @test_throws ArgumentError Base.invokelatest(kernel_argument!, ["eta=0.02", "gauss=0.01"])
    arguments = ["2", "interlayer=fang_kaxiras", "x"]
    @test Base.invokelatest(interlayer_argument!, arguments) === :fang_kaxiras && arguments == ["2", "x"]
    @test Base.invokelatest(interlayer_argument!, ["2"]) === DEFAULT_INTERLAYER
    @test_throws Exception Base.invokelatest(interlayer_argument!, ["interlayer=unknown"])
    meta(name) = sprint(io -> Base.invokelatest(interlayer_meta, io, name))
    @test meta(:fang_kaxiras) == "" && meta(FANG_KAXIRAS) == ""         # a Fang–Kaxiras meta.txt has no interlayer line
    @test meta(:analytic_refit_6_7) == "interlayer analytic_refit_6_7\n" == meta(ANALYTIC_REFIT_6_7)
    # the CPU recurrence in single precision (the cpu_workers path of linecut_gpu)
    window = Window(stack, stack.K[2] + SVector(0.01, 0.02), 0.25, 6.0)
    B_H, _ = spectral_bound(model, 0.25)
    H̃ = U.scaled(hamiltonian(model, window), 0.95 / B_H, B_H)
    c = [o for t in 1:3 for o in orbitals(zero_label(window, t)) if zero_label(window, t) > 0]
    @test chebyshev_moments(SparseMatrixCSC{ComplexF32,Int}(H̃), c, 200) ≈ chebyshev_moments(H̃, c, 200) atol = 2e-5
    @test_throws ArgumentError U.scaled(hamiltonian(model, window), 1.1 / B_H, B_H)          # s B_H > 1
end

@testset "reachable rows and sliced ELLPACK storage (src/sell.jl)" begin
    # two blocks that are not coupled and three empty rows, in a random order of the rows
    A = sprand(ComplexF64, 70, 70, 0.08)
    B = sprand(ComplexF64, 45, 45, 0.10)
    M = blockdiag(A + A', B + B', spzeros(ComplexF64, 3, 3))
    shuffle = randperm(118)
    M = M[shuffle, shuffle]
    M̃ = M / (1.1 * maximum(sum(abs, M; dims = 2)))               # spectrum in (−1, 1)
    start = [findfirst(==(1), shuffle), findfirst(==(2), shuffle)]  # two rows of the first block
    # reachable: the support of (|M| + I)ⁿ e_c
    x = zeros(118); x[start] .= 1
    for _ in 1:118
        x = (abs.(M) + I) * x
        x ./= maximum(x)
    end
    R = reachable(M, start)
    @test R == (x .> 0)
    @test 2 ≤ count(R) ≤ 70
    @test_throws ArgumentError reachable(M, [0])
    @test_throws ArgumentError reachable(M, [119])
    # the moments are those of the block on the reachable rows
    rows = findall(R)
    inside = [findfirst(==(c), rows) for c in start]
    @test chebyshev_moments(M̃[rows, rows], inside, 60) ≈ chebyshev_moments(M̃, start, 60) atol = 1e-13
    # storage: a symmetric permutation of the block, padded with zeros
    for (S, expected) in ((SlicedELL(M̃; reach = start), rows), (SlicedELL(M̃), collect(1:118)), (SlicedELL(M̃; reach = start, sort_window = 5), rows))
        n = size(S, 1)
        @test sort(S.rows) == expected
        @test S.position[S.rows] == 1:n
        @test count(>(0), S.position) == n
        @test SparseMatrixCSC(S) == M̃[S.rows, S.rows]
        @test S.offset[end] == length(S.val) == length(S.col) == U.SLICE * sum(S.width)
        @test all(i -> 1 ≤ i ≤ n, S.col)
        @test count(!iszero, S.val) == nnz(M̃[S.rows, S.rows])
        @test chebyshev_moments(S, start, 61) ≈ chebyshev_moments(M̃, start, 61) atol = 1e-13
    end
    @test SlicedELL(M̃; reach = start, sort_window = 1).rows == rows                      # no sorting: the order of the matrix
    lengths = [nnz(M̃[i, :]) for i in SlicedELL(M̃; sort_window = 118).rows]
    @test issorted(lengths; rev = true)                                                   # one window: longest rows first
    S = SlicedELL(M̃, ComplexF32; reach = start)
    @test eltype(S) == ComplexF32 && S.val isa Vector{ComplexF32}
    @test SparseMatrixCSC(S) == ComplexF32.(M̃[S.rows, S.rows])
    @test_throws ArgumentError chebyshev_moments(S, [findfirst(==(71), shuffle)], 4)      # a row of the other block
    # the Hamiltonian of a window
    window = Window(stack, stack.K[2] + SVector(0.01, 0.02), 0.25, 6.0)
    B_H, _ = spectral_bound(model, 0.25)
    H̃ = U.scaled(hamiltonian(model, window), 0.95 / B_H, B_H)
    c = [o for t in 1:3 for o in orbitals(zero_label(window, t)) if zero_label(window, t) > 0]
    @test chebyshev_moments(SlicedELL(H̃; reach = c), c, 80) ≈ chebyshev_moments(H̃, c, 80) atol = 1e-12
end

@testset "GPU recurrence (extension UnrelaxedTTGCUDAExt)" begin
    if HAS_CUDA && CUDA.functional()
        q = stack.K[2] + SVector(0.01, 0.02)
        W = 0.25
        window = Window(stack, q, W, 6.0)
        B_H, _ = spectral_bound(model, W)
        s = 0.95 / B_H
        H̃ = U.scaled(hamiltonian(model, window), s, B_H)
        start = [o for t in 1:3 for o in orbitals(zero_label(window, t)) if zero_label(window, t) > 0]
        @test length(start) == 6
        # the upload is the matrix itself, also after the conversion to single precision
        A = sprand(ComplexF64, 40, 40, 0.2)
        @test SparseMatrixCSC(gpu_matrix(A)) == A
        @test SparseMatrixCSC(gpu_matrix(A, ComplexF32)) == SparseMatrixCSC{ComplexF32,Int32}(A)
        # the same moments as on the CPU, for even and odd P
        for P in (1, 2, 3, 4, 7, 200, 201)
            μ = chebyshev_moments(H̃, start, P)
            @test chebyshev_moments(gpu_matrix(H̃), start, P) ≈ μ atol = 1e-11
            @test chebyshev_moments(gpu_matrix(H̃, ComplexF32), start, P) ≈ μ atol = 1e-4
        end
        @test chebyshev_moments(gpu_matrix(H̃), Int[], 5) == zeros(5)
        # the kernel on the sliced ELLPACK storage, with all rows and with the reachable rows only
        for T in (ComplexF64, ComplexF32), reach in (nothing, start)
            G = gpu_matrix(SlicedELL(H̃, T; reach))
            tolerance = T == ComplexF64 ? 1e-11 : 1e-4
            for P in (1, 2, 3, 4, 7, 200, 201)
                @test chebyshev_moments(G, start, P) ≈ chebyshev_moments(H̃, start, P) atol = tolerance
            end
            @test chebyshev_moments(G, start, 201) == chebyshev_moments(G, start, 201)   # the sums have a fixed order
            @test chebyshev_moments(G, start[3:4], 50) ≈ chebyshev_moments(H̃, start[3:4], 50) atol = tolerance
            @test chebyshev_moments(G, Int[], 5) == zeros(5)
            CUDA.unsafe_free!(G)
        end
        D = blockdiag(sparse(ComplexF64[0.1 0.2; 0.2 0.1]), sparse(ComplexF64[0.3;;]))
        @test_throws ArgumentError chebyshev_moments(gpu_matrix(SlicedELL(D; reach = [1])), [3], 4)   # row 3 is not stored
        # more than six start orbitals: the kernel is compiled for blocks of 1024 threads (it spills
        # registers instead of failing at launch) and gives the same moments as the CPU
        seven = [o for s in 1:4 for o in orbitals(s)][1:7]
        G = gpu_matrix(SlicedELL(H̃))
        @test chebyshev_moments(G, seven, 51) ≈ chebyshev_moments(H̃, seven, 51) atol = 1e-11
        CUDA.unsafe_free!(G)
        # the drivers: a tiny line cut (6 momenta) with resume, refusals and the stop at an error
        include(joinpath(@__DIR__, "..", "examples", "production_linecut_gpu.jl"))
        include(joinpath(@__DIR__, "..", "examples", "choose_W.jl"))
        run(; kwargs...) = Base.invokelatest(linecut_gpu; set = 1, P = 64, Nq = 1, W = 0.25, L = 6.0,
                                             consumers = 1, builders = 1, log = devnull, kwargs...)
        mktempdir() do directory
            folder = joinpath(directory, "cut")
            @test run(; directory = folder) == 6
            files = filter(name -> startswith(name, "mu_"), readdir(folder))
            @test files == [@sprintf("mu_%04d.bin", i) for i in 1:6]
            @test all(name -> filesize(joinpath(folder, name)) == 8 * 64, files)
            μ₃ = read!(joinpath(folder, "mu_0003.bin"), zeros(64))
            @test run(; directory = folder) == 0                          # resume: nothing left to do
            @test run(; directory = folder, drop = 0, W = 1 // 4) == 0     # numbers are written as Float64
            @test !isdir(joinpath(folder, ".lock"))                       # the lock is released
            lock_directory(folder)                                        # a second run at the same time is refused
            @test_throws ArgumentError run(; directory = folder)
            unlock_directory(folder)
            write(joinpath(folder, "mu_0002.bin"), zeros(64))             # zeros (power failure): computed again
            @test run(; directory = folder) == 1
            write(joinpath(folder, "mu_0003.bin"), μ₃[1:10])              # a file cut short is computed again
            @test run(; directory = folder) == 1
            @test read!(joinpath(folder, "mu_0003.bin"), zeros(64)) ≈ μ₃ atol = 1e-12
            @test_throws ArgumentError run(; directory = folder, P = 128)  # other parameters: refused
            @test_throws ArgumentError run(; directory = folder, consumers = 0)
            # ‖Ĥ_q‖_∞ > B_H: the first error stops the run and is thrown; no temporary file is left
            other = joinpath(directory, "small_B_H")
            failure = try run(; directory = other, B_H = 0.5); nothing catch e; e end
            @test failure isa CapturedException && occursin("exceeds B_H = 0.5", sprint(showerror, failure))
            @test filter(name -> name != "meta.txt", readdir(other)) == []  # no moments, no temporary file, no lock
            # choose_W writes into a claimed folder and refuses one with other parameters
            sweep = joinpath(directory, "sweep")
            result = Base.invokelatest(choose_W; set = 1, L = 6.0, P = 64, candidates = (0.2,), W_ref = 0.25, Nq = 1,
                                       momenta = 1:2:5, E = range(-0.2, 0.2; length = 41), log = devnull, directory = sweep)
            @test result.choice == (maximum(result.difference) ≤ result.floor ? 0.2 : 0.25)   # the selection rule
            @test isfile(joinpath(sweep, "mu_W0.200000_q0001.bin")) && isfile(joinpath(sweep, "mu_W0.250000_q0005.bin"))
            @test occursin("chosen_W", read(joinpath(sweep, "result.txt"), String))
            @test !isdir(joinpath(sweep, ".lock"))
            @test_throws ArgumentError Base.invokelatest(choose_W; set = 1, L = 7.0, P = 64, candidates = (0.2,), W_ref = 0.25,
                                       Nq = 1, momenta = 1:2:5, log = devnull, directory = sweep)
            @test_throws ArgumentError Base.invokelatest(choose_W; set = 1, L = 6.0, P = 64, candidates = (0.2,), W_ref = 0.25,
                                       Nq = 1, momenta = 1:2:5, log = devnull, directory = folder)          # a line-cut folder
            @test !isdir(joinpath(folder, ".lock"))
        end
    else
        @info "GPU test set skipped: CUDA.jl is not in the environment, or no device is usable"
    end
end

end
