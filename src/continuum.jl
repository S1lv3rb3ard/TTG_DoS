# The continuum model of Appendix G on the labels of a window (manuscript, Section 5 and
# Appendix G).

"""
    dirac_velocity(shells, stack; t = 2, dk = 1e-5) -> ħv_F (eV Å)

The Dirac velocity of the intralayer model: the mean over 12 directions e of
|∂_e [h̃_t(k)]_{AB}| at k = K_t, by central differences of step `dk` (Å⁻¹). It is the same for
every layer (the layers differ by a rotation). For Jung–MacDonald Table II this is the value
5.577 eV Å of `getMonolayerDirac` in TTG_DoS.
"""
function dirac_velocity(shells::Shells, stack::Stack{T}; t::Integer = 2, dk::Real = 1e-5) where {T}
    K = stack.K[t]
    total = zero(T)
    for n in 0:11
        e = Vec2{T}(cospi(n / 6), sinpi(n / 6))
        hp = bloch(shells, stack, t, K + dk * e)
        hm = bloch(shells, stack, t, K - dk * e)
        total += abs(hp[1, 2] - hm[1, 2]) / (2dk)
    end
    return total / 12
end

"""
    ContinuumModel(stack; v_F = dirac_velocity(Shells(stack.a), stack), ω₀ = 0.104, ω₁ = 0.104)

The continuum model of Appendix G for the K valley: rotated Dirac blocks with velocity `v_F`
(eV Å) and the three tunnelling matrices T^{(n)} with AA and AB strengths `ω₀`, `ω₁` (eV)
between the layer pairs 1–2 and 2–3. The default `v_F` is that of the tight-binding intralayer
model (Jung–MacDonald Table I), so that the two models share the Dirac velocity. The default
ω₀ = ω₁ = 0.104 eV is fitted to the default tight-binding model: for the three momentum transfers
of length ‖K‖₂ its interlayer block has four entries of the same modulus, 0.10406 to 0.10473 eV
for the pairs of layers of the angle sets 1, 2, 5 and 6 (the isotropic V₀ gives 0.124 eV, the
sixfold term lowers it by 0.020 eV, and the threefold term adds an imaginary part of 4 to 8 meV
that the continuum model does not have). Until version 0.8 the defaults were ω₀ = 0.07,
ω₁ = 0.11 eV.

[`hamiltonian`](@ref) assembles it on the labels of a [`Window`](@ref), and
[`spectral_bound`](@ref) bounds its norm, so the line-cut and LDoS drivers accept it in place
of a [`Model`](@ref). The field `E_D` is 0 (the Dirac points are at E = 0).
"""
struct ContinuumModel{T<:Real}
    stack::Stack{T}
    v_F::T
    ω₀::T
    ω₁::T
    E_D::T
end

function ContinuumModel(stack::Stack{T}; v_F::Real = dirac_velocity(Shells(stack.a), stack), ω₀::Real = 0.104,
        ω₁::Real = 0.104) where {T}
    v_F > 0 || throw(ArgumentError("v_F must be positive"))
    ω₀ ≥ 0 && ω₁ ≥ 0 || throw(ArgumentError("ω₀ and ω₁ must be nonnegative"))
    return ContinuumModel{T}(stack, T(v_F), T(ω₀), T(ω₁), zero(T))
end

"""
    moire_offset(stack, x)

∑_{s≠t} (B_s − B_t) m_s for the label x = (G, t), so that ζ(x) = q − K̃_t + `moire_offset(stack, x)`
(eq. (4.7)).
"""
@inline function moire_offset(stack::Stack, x::Label)
    t = x.layer
    k, l = others(t)
    return (stack.B[k] - stack.B[t]) * x.m[k] + (stack.B[l] - stack.B[t]) * x.m[l]
end

"""
    tunnelling(model, n) -> 2×2 SMatrix

T^{(n)} of Appendix G: ω₀ on the diagonal, ω₁ e^{−2πi(n−1)/3} at (A, B) and ω₁ e^{2πi(n−1)/3}
at (B, A).
"""
function tunnelling(model::ContinuumModel{T}, n::Integer) where {T}
    φ = cis(2T(π) * (n - 1) / 3)
    return SMatrix{2,2,Complex{T},4}(model.ω₀, model.ω₁ * φ, model.ω₁ * conj(φ), model.ω₀)
end

"""
    hamiltonian(model::ContinuumModel, window) -> SparseMatrixCSC

The continuum Hamiltonian of Appendix G on the labels of `window` (all three layers in the K
valley, K̃_t = K_t). The intralayer block of a label x of layer t is the rotated Dirac operator
at the shifted momentum ζ(x) of eq. (4.7),

    [0  v_F e^{−iθ_t}(ζ₁ + iζ₂);  v_F e^{iθ_t}(ζ₁ − iζ₂)  0],

and a label x of layer a ∈ {1, 2} is coupled to the labels y of layer b = a + 1 with the same
spectator vector G_l and

    ζ(y) = ζ(x) + q^{(n)},      q^{(n)} = 𝔑_{(1−n)2π/3}(K_a − K_b),   n = 1, 2, 3,

by T^{(n)} ([`tunnelling`](@ref)); for n = 1 the momentum K_b + ζ(y) equals K_a + ζ(x). The
matrix is Hermitian. Labels whose partner is not in the window lose that coupling, as in the
tight-binding truncation.

The conventions (ζ in place of a reflected momentum, the sign of the momentum transfer, the
orientation of the rotation and the sign of the Dirac block) are those of the first-order Taylor
expansion of the tight-binding model: with the threefold term of the interlayer hopping removed
and the first-shell blocks scaled to the modulus ω₀ = ω₁, the two matrices have the same
spectrum on a window (see the tests). The MATLAB code of TTG_DoS uses the reflected momentum
S(x) − (q − K_t), which does not reproduce that expansion. Until version 0.8 the Dirac block had
the opposite sign. That matrix is −D H D with D = ±1 on the layers, so its spectrum and its
momentum LDoS are those of this model with E replaced by −E. The earlier test, at a tenth of the
coupling on the twelve eigenvalues nearest to zero, preferred that sign, but it does not decide:
which of two eigenvalues near ±E is the twelfth depends on terms below 1 meV (here the threefold
term of the interlayer hopping). On the whole spectrum of a window the present sign is 9 to 14
times closer to the Taylor expansion at a tenth of the coupling, and exact without that term.
"""
function hamiltonian(model::ContinuumModel{T}, window::Window{T}) where {T}
    stack, q = model.stack, window.q
    for t in 1:3
        norm(window.K̃[t] - stack.K[t]) < 1e-9 * stack.Knorm ||
            throw(ArgumentError("the continuum model needs K̃_t = K_t for every layer; layer $t has K̃_t = $(window.K̃[t])"))
    end
    n = dimension(window)
    I, J, V = Int[], Int[], Complex{T}[]
    sizehint!(I, 8n); sizehint!(J, 8n); sizehint!(V, 8n)
    for (s, x) in enumerate(window.labels)
        ζ = window.ζ[s]
        θ = deg2rad(stack.θ[x.layer])
        k₊ = complex(ζ[1], ζ[2])
        push!(I, 2s - 1); push!(J, 2s); push!(V, model.v_F * cis(-θ) * k₊)
        push!(I, 2s); push!(J, 2s - 1); push!(V, model.v_F * cis(θ) * conj(k₊))
    end
    for a in 1:2
        b, l = a + 1, a == 1 ? 3 : 1
        q₁ = stack.K[a] - stack.K[b]
        transfers = (q₁, rotation(T(-120)) * q₁, rotation(T(120)) * q₁)                   # q^{(n)}
        M = stack.B[a] - stack.B[b]
        M⁻¹ = inv(M)
        for s in window.layers[a]
            x = window.labels[s]
            Sₓ = moire_offset(stack, x)
            for n in 1:3
                # ζ(y) − ζ(x) = S(y) − S(x) + q^{(1)} = q^{(n)}, S(y) = (B_a − B_b) m′_a + (B_l − B_b) m_l
                rhs = Sₓ - q₁ + transfers[n] - (stack.B[l] - stack.B[b]) * x.m[l]
                mₐ = round.(Int, M⁻¹ * rhs)
                norm(M * mₐ - rhs) < 1e-9 * stack.Knorm || continue
                y = Label(b, setindex(setindex(x.m, mₐ, a), zero(mₐ), b))
                s′ = get(window.index, y, 0)
                s′ == 0 && continue
                block = tunnelling(model, n)
                for β in 1:2, α in 1:2
                    push!(I, 2s - 2 + α); push!(J, 2s′ - 2 + β); push!(V, block[α, β])
                    push!(I, 2s′ - 2 + β); push!(J, 2s - 2 + α); push!(V, conj(block[α, β]))
                end
            end
        end
    end
    return sparse(I, J, V, n, n)
end

"""
    spectral_bound(model::ContinuumModel, W) -> (B_H, 𝔍)

The row-sum bound of the continuum Hamiltonian on windows of radius `W` (a number or a
triple): the Dirac block of a label is at most v_F max_t W_t, and a label is coupled to at
most three labels of each neighbouring layer, so 𝔍 = 6(ω₀ + ω₁) (layer 2 has two neighbours).
B_H = v_F max_t W_t + 𝔍 bounds ‖Ĥ‖₂ for every q and L.
"""
function spectral_bound(model::ContinuumModel{T}, W) where {T}
    𝔍 = 6 * (model.ω₀ + model.ω₁)
    return model.v_F * maximum(triple(T, W)) + 𝔍, 𝔍
end
