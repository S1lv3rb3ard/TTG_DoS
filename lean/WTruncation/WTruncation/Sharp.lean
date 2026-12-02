import WTruncation.Lemma

/-!
# The lemma with the ring step `s τ` in place of `s (τ + W)`

One nonzero interlayer entry, from `x` to `y`, maps the shifted momentum by
`ζ_y = Rot(θ_k - θ_i) ζ_x + (ξ - Rot(θ_k - θ_i) ξ)` with `‖ξ‖ ≤ τ` (`InterHop.center`). The
rotation does not change the length, so the length of the shifted momentum changes by at most
`2 |sin((θ_i - θ_k)/2)| τ`, whatever `‖ζ_x‖` is (`InterHop.abs_norm_zeta_sub_le`). The rings of
the window are defined by this length, so the ring step `s (τ + W)` of `entry_bound` can be
replaced by `s τ`. The same step bounds the change of the Dirac distance
(`InterHop.abs_dirac_sub_le`).

* `entry_bound_sharp`, `w_truncation_lemma_sharp`, `w_truncation_lemma_hex_sharp`: the results of
  `WTruncation.Concrete` and `WTruncation.Lemma` with `N_W = ⌊(W - W₀) / (s τ)⌋` and `τ > 0`.
  The proofs are those of the earlier files, with the new step in the two ring hypotheses.
-/

namespace WTruncation

open scoped InnerProductSpace

open Complex Metric

section SharpHop

variable {ι Ω : Type*} [Fintype ι] {q : ℂ} {lay : Ω → ι} {G : Ω → ι → ℂ} {τ : ℝ} {x y : Ω}

/-- One interlayer entry changes the length of the shifted momentum by at most
`2 |sin((θ_i - θ_k)/2)| τ`. -/
theorem InterHop.abs_norm_zeta_sub_le (θ : ι → ℝ) (Kt : ℂ) (hG0 : ∀ x, G x (lay x) = 0)
    (h : InterHop q lay G τ x y) :
    |‖zeta θ q Kt lay G y‖ - ‖zeta θ q Kt lay G x‖|
      ≤ 2 * |Real.sin ((θ (lay x) - θ (lay y)) / 2)| * τ := by
  have hc := h.center θ Kt hG0
  set ξ := mom q G x + G y (lay x) with hξ
  set φ := θ (lay y) - θ (lay x) with hφ
  rw [rot_sub] at hc
  have e1 : zeta θ q Kt lay G y = (ξ - rot φ ξ) + rot φ (zeta θ q Kt lay G x) := by
    linear_combination -hc
  have e2 : rot φ (zeta θ q Kt lay G x) = zeta θ q Kt lay G y - (ξ - rot φ ξ) := by
    rw [e1]
    ring
  have hn : ‖ξ - rot φ ξ‖ ≤ 2 * |Real.sin ((θ (lay x) - θ (lay y)) / 2)| * τ := by
    rw [norm_sub_rot, hφ, abs_sin_half_sub_comm]
    exact mul_le_mul_of_nonneg_left h.2.2 (by positivity)
  have n1 : ‖zeta θ q Kt lay G y‖ ≤ ‖ξ - rot φ ξ‖ + ‖zeta θ q Kt lay G x‖ := by
    rw [e1, ← norm_rot φ (zeta θ q Kt lay G x)]
    exact norm_add_le _ _
  have n2 : ‖zeta θ q Kt lay G x‖ ≤ ‖zeta θ q Kt lay G y‖ + ‖ξ - rot φ ξ‖ := by
    rw [← norm_rot φ (zeta θ q Kt lay G x), e2]
    exact norm_sub_le _ _
  rw [abs_sub_le_iff]
  constructor <;> linarith

end SharpHop

section SharpOperator

variable {ι Ω : Type*} [Fintype ι] {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
  [CompleteSpace ℋ] {b : HilbertBasis Ω ℂ ℋ} {D V : ℋ →L[ℂ] ℋ} {θ : ι → ℝ} {q Kt : ℂ}
  {lay : Ω → ι} {G : Ω → ι → ℂ} {Λ : AddSubgroup ℂ} {K0 : Set ℂ} {τ ω W₀ W s E h ε α : ℝ}

/-- **Eq. (entry) of the addendum, with `c = 5`.** Let `N_W = ⌊(W - W₀) / (s τ)⌋`.

* `χ = 1`: if the label `x₀` lies in the window, `‖ζ_{x₀}‖ < W`, the entries at `x₀` of
  `δ_ε(E - Ĥ)` and of `δ_ε(E - P_W Ĥ P_W)` differ by at most `entryBound α h ε N_W`, where `P_W`
  is the projection onto the window `{x : ‖ζ_x‖ < W}`.
* `χ = 0`: if the Dirac distance of `x₀` is at least `W`, the entry at `x₀` of `δ_ε(E - Ĥ)` is
  at most `entryBound α h ε N_W`.

`hgap` is (H1) in operator form. `W ≤ ω` is used only through `dirac_eq_norm_zeta`. -/
theorem entry_bound_sharp (hH : IsLayerOperator b D V θ q lay G Λ K0 τ s h) (hKt : Kt ∈ K0)
    (hsep : ∀ a ∈ K0, ∀ c ∈ K0, a ≠ c → 2 * ω ≤ dist a c)
    (hh : 0 < h) (hε : 0 < ε) (hεh : ε ≤ h) (hα : 0 < α) (hs : 0 < s) (hτ : 0 < τ)
    (hWω : W ≤ ω)
    (hgap : ∀ ψ : ℋ, proj b {x | W₀ ≤ dirac θ q lay G K0 x} ψ = ψ →
      (2 + α) * h * ‖ψ‖ ≤ ‖(E : ℂ) • ψ - D ψ‖)
    (x₀ : Ω) :
    (‖zeta θ q Kt lay G x₀‖ < W →
      ‖⟪b x₀, cfc (gaussC ε E) (D + V) (b x₀)⟫_ℂ
          - ⟪b x₀, cfc (gaussC ε E)
              (proj b {x | ‖zeta θ q Kt lay G x‖ < W} * (D + V)
                * proj b {x | ‖zeta θ q Kt lay G x‖ < W}) (b x₀)⟫_ℂ‖
        ≤ entryBound α h ε (ringCount W₀ W (s * τ))) ∧
    (W ≤ dirac θ q lay G K0 x₀ →
      ‖⟪b x₀, cfc (gaussC ε E) (D + V) (b x₀)⟫_ℂ‖
        ≤ entryBound α h ε (ringCount W₀ W (s * τ))) := by
  have hDV : IsSelfAdjoint (D + V) := hH.saD.add hH.saV
  have hw0 : 0 < s * τ := by positivity
  by_cases hN : ringCount W₀ W (s * τ) = 0
  · rw [hN]
    constructor
    · intro _
      have hc := compression_isSelfAdjoint
        (proj_isSelfAdjoint (b := b) {x | ‖zeta θ q Kt lay G x‖ < W}) hDV
      simpa using entry_trivial (b := b) (α := α) hDV hc hε hεh E x₀ (χ := 1) (by simp)
    · intro _
      simpa using entry_trivial (b := b) (α := α) hDV hDV hε hεh E x₀ (χ := 0) (by simp)
  · have hWW := lt_of_ringCount_ne_zero hw0 hN
    have hwidth := width_le hw0 hN
    have hDd : ∀ x y, ⟪b x, D (b y)⟫_ℂ ≠ 0 → dirac θ q lay G K0 x = dirac θ q lay G K0 y := by
      intro x y hxy
      obtain ⟨h1, h2⟩ := hH.intra x y hxy
      unfold dirac mom
      rw [h1, h2]
    have hDz : ∀ x y, ⟪b x, D (b y)⟫_ℂ ≠ 0 →
        ‖zeta θ q Kt lay G x‖ = ‖zeta θ q Kt lay G y‖ := by
      intro x y hxy
      obtain ⟨h1, h2⟩ := hH.intra x y hxy
      unfold zeta
      rw [h1, h2]
    have hVd : ∀ x y, ⟪b x, V (b y)⟫_ℂ ≠ 0 →
        |dirac θ q lay G K0 y - dirac θ q lay G K0 x|
          ≤ (W - W₀) / ringCount W₀ W (s * τ) := by
      intro x y hxy
      have h1 := (hH.inter x y hxy).abs_dirac_sub_le θ Λ K0 hH.inv hH.latt hH.own
      have h2 := mul_le_mul_of_nonneg_right (hH.angle x y hxy) hτ.le
      linarith
    have hVz : ∀ x y, ⟪b x, V (b y)⟫_ℂ ≠ 0 → ‖zeta θ q Kt lay G x‖ < W →
        |‖zeta θ q Kt lay G y‖ - ‖zeta θ q Kt lay G x‖|
          ≤ (W - W₀) / ringCount W₀ W (s * τ) := by
      intro x y hxy _
      have h1 := (hH.inter x y hxy).abs_norm_zeta_sub_le θ Kt hH.own
      have h2 := mul_le_mul_of_nonneg_right (hH.angle x y hxy) hτ.le
      linarith
    have hzd : ∀ x, ‖zeta θ q Kt lay G x‖ < W →
        dirac θ q lay G K0 x = ‖zeta θ q Kt lay G x‖ := fun x hx ↦
      dirac_eq_norm_zeta θ q Kt lay G Λ K0 hH.inv hKt x (hH.latt x) ω hsep (hx.le.trans hWω)
    exact ⟨fun hx₀ ↦ entry_window hH.saD hH.saV hH.normV hh hε hεh hα hN hWW hDd hDz hVd hVz
        hzd hgap hx₀,
      fun hx₀ ↦ entry_outside hH.saD hH.saV hH.normV hh hε hεh hα hN hWW hDd hVd hgap hx₀⟩

end SharpOperator

section SharpLemma

variable {ι Ω : Type*} [Fintype ι] {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
  [CompleteSpace ℋ] {b : HilbertBasis Ω ℂ ℋ} {θ : ι → ℝ} {lay : Ω → ι} {G : Ω → ι → ℂ}
  {Λ : AddSubgroup ℂ} {K0 : Set ℂ} {τ ω W₀ W s E h ε α : ℝ} {I : Type*}

/-- **The W-truncation lemma (addendum, Section 6, bound (bound)).**

Data: a finite set `S` of indices `i` (layer, sublattice, grid point) with weights `w i ≥ 0`,
`∑ w i ≤ 1`; for each `i` the base momentum `q i`, the operator `D i + V i` (`Ĥ_q^τ`), the zero
label `x₀ i` and the point `Kt i` that fixes the centres `K̃_t = Rot(θ_t) Kt i` of the window.

Hypotheses: `IsLayerOperator` (structure of (2.53)–(2.54), `‖V i‖ ≤ h`); `0 < ε ≤ h`, `α > 0`;
two different `K`-points are at least `2ω` apart and `0 < W ≤ ω`; (H1) in block form, with
`η = (2 + α) h`: for every site `(l, g)` at Dirac distance at least `W₀`, the block of `D i` at
this site satisfies `‖(E - D i) φ‖ ≥ η ‖φ‖`; and `hχ`: each zero label lies in the window or has
Dirac distance at least `W`.

Conclusion: the weighted sum of the entries of `δ_ε(E - Ĥ_q^τ)` at the zero labels and the
weighted sum, over the indices whose zero label lies in the window, of the entries of
`δ_ε(E - P_W Ĥ_q^τ P_W)` differ by at most
`5 (ε⁻¹ exp(-α² h² / (8 ε²)) + h² ε⁻³ (2/(2+α))^(2 ⌈N_W/2⌉))`,
`N_W = ⌊(W - W₀) / (s τ)⌋`. -/
theorem w_truncation_lemma_sharp (S : Finset I) (w : I → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hsum : ∑ i ∈ S, w i ≤ 1) (D V : I → ℋ →L[ℂ] ℋ) (q Kt : I → ℂ) (x₀ : I → Ω)
    (hH : ∀ i ∈ S, IsLayerOperator b (D i) (V i) θ (q i) lay G Λ K0 τ s h)
    (hKt : ∀ i ∈ S, Kt i ∈ K0)
    (hsep : ∀ a ∈ K0, ∀ c ∈ K0, a ≠ c → 2 * ω ≤ dist a c)
    (hh : 0 < h) (hε : 0 < ε) (hεh : ε ≤ h) (hα : 0 < α) (hs : 0 < s) (hτ : 0 < τ)
    (hWω : W ≤ ω)
    (hH1 : ∀ i ∈ S, ∀ (l : ι) (g : ι → ℂ),
      W₀ ≤ infDist (q i + ∑ t, g t) (layerSet θ K0 l) →
        ∀ φ : ℋ, proj b {x | lay x = l ∧ G x = g} φ = φ →
          (2 + α) * h * ‖φ‖ ≤ ‖(E : ℂ) • φ - D i φ‖)
    (hχ : ∀ i ∈ S, ‖zeta θ (q i) (Kt i) lay G (x₀ i)‖ < W ∨
      W ≤ dirac θ (q i) lay G K0 (x₀ i)) :
    ‖∑ i ∈ S, (w i : ℂ) * ⟪b (x₀ i), cfc (gaussC ε E) (D i + V i) (b (x₀ i))⟫_ℂ
        - ∑ i ∈ S with ‖zeta θ (q i) (Kt i) lay G (x₀ i)‖ < W,
            (w i : ℂ) * ⟪b (x₀ i), cfc (gaussC ε E)
              (proj b {x | ‖zeta θ (q i) (Kt i) lay G x‖ < W} * (D i + V i)
                * proj b {x | ‖zeta θ (q i) (Kt i) lay G x‖ < W}) (b (x₀ i))⟫_ℂ‖
      ≤ entryBound α h ε (ringCount W₀ W (s * τ)) := by
  have hb : ∀ i ∈ S, _ := fun i hi ↦
    entry_bound_sharp (hH i hi) (hKt i hi) hsep hh hε hεh hα hs hτ hWω
      (gap_of_site_blocks (hH i hi) (by positivity) (hH1 i hi)) (x₀ i)
  exact weighted_sum_filter_le S w hw hsum _ _ _ (entryBound_nonneg hα hε _)
    (fun i hi hp ↦ (hb i hi).1 hp) (fun i hi hp ↦ (hb i hi).2 ((hχ i hi).resolve_left hp))

/-- **The lemma for the honeycomb lattice.** `b₁, b₂` are reciprocal basis vectors of equal
length at an angle of 120 degrees, `K = (2 b₁ + b₂)/3`, `K' = (b₁ + 2 b₂)/3`,
`ω = ½ ‖K - K'‖`. For each index `i`, `x₀ i` is a zero label (`G (x₀ i) = 0`) of the layer
`j = lay (x₀ i)`, the base momentum `q i = Rot(θ_j) (c₁ b₁ + c₂ b₂)`, `0 ≤ c₁, c₂ < 1`, lies in
the Brillouin zone `Γ_j^*`, and `Kt i ∈ {K, K'}` is such that `Rot(θ_j) Kt i` is the point of
`{K_j, K_j'}` closest to `q i`. Then `‖ζ_{x₀}‖ < W` says `q i ∈ B_W(K_j) ∪ B_W(K_j')`, and the
hypothesis `hχ` of `w_truncation_lemma` holds by equation (chi).

(H1): `U l g` is the finite set of labels of the site `(l, g)` (the labels `(G, lα)`,
`α ∈ 𝒜_l`), and `blockMatrix b (D i) (U l g)` is the block of the intralayer part at this site,
whose spectrum is `σ_l(p)`, `p = q i + ∑ t, g t`. For every site at Dirac distance at least `W₀`
the spectrum of the block has distance at least `η = (2 + α) h` from `E`. -/
theorem w_truncation_lemma_hex_sharp [DecidableEq Ω] (b₁ b₂ : ℂ) (hb : ‖b₁‖ = ‖b₂‖)
    (h12 : (b₁ * (starRingEnd ℂ) b₂).re = -‖b₁‖ ^ 2 / 2)
    (S : Finset I) (w : I → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hsum : ∑ i ∈ S, w i ≤ 1) (D V : I → ℋ →L[ℂ] ℋ) (q Kt : I → ℂ) (x₀ : I → Ω)
    (c₁ c₂ : I → ℝ)
    (hH : ∀ i ∈ S, IsLayerOperator b (D i) (V i) θ (q i) lay G (hexLattice b₁ b₂)
      (hexK b₁ b₂) τ s h)
    (hx₀ : ∀ i ∈ S, ∀ t, G (x₀ i) t = 0)
    (hq : ∀ i ∈ S, q i = rot (θ (lay (x₀ i))) ((c₁ i : ℂ) * b₁ + (c₂ i : ℂ) * b₂))
    (hc₁ : ∀ i ∈ S, 0 ≤ c₁ i ∧ c₁ i < 1) (hc₂ : ∀ i ∈ S, 0 ≤ c₂ i ∧ c₂ i < 1)
    (hKt : ∀ i ∈ S, Kt i = (2 * b₁ + b₂) / 3 ∨ Kt i = (b₁ + 2 * b₂) / 3)
    (hmin : ∀ i ∈ S,
      ‖q i - rot (θ (lay (x₀ i))) (Kt i)‖ ≤ ‖q i - rot (θ (lay (x₀ i))) ((2 * b₁ + b₂) / 3)‖ ∧
      ‖q i - rot (θ (lay (x₀ i))) (Kt i)‖ ≤ ‖q i - rot (θ (lay (x₀ i))) ((b₁ + 2 * b₂) / 3)‖)
    (hh : 0 < h) (hε : 0 < ε) (hεh : ε ≤ h) (hα : 0 < α) (hs : 0 < s) (hτ : 0 < τ)
    (hWω : W ≤ ‖(2 * b₁ + b₂) / 3 - (b₁ + 2 * b₂) / 3‖ / 2)
    (U : ι → (ι → ℂ) → Finset Ω) (hU : ∀ l g x, x ∈ U l g ↔ lay x = l ∧ G x = g)
    (hH1 : ∀ i ∈ S, ∀ (l : ι) (g : ι → ℂ),
      W₀ ≤ infDist (q i + ∑ t, g t) (layerSet θ (hexK b₁ b₂) l) →
        ∀ t ∈ spectrum ℂ (blockMatrix b (D i) (U l g)), (2 + α) * h ≤ ‖(E : ℂ) - t‖) :
    ‖∑ i ∈ S, (w i : ℂ) * ⟪b (x₀ i), cfc (gaussC ε E) (D i + V i) (b (x₀ i))⟫_ℂ
        - ∑ i ∈ S with ‖q i - rot (θ (lay (x₀ i))) (Kt i)‖ < W,
            (w i : ℂ) * ⟪b (x₀ i), cfc (gaussC ε E)
              (proj b {x | ‖zeta θ (q i) (Kt i) lay G x‖ < W} * (D i + V i)
                * proj b {x | ‖zeta θ (q i) (Kt i) lay G x‖ < W}) (b (x₀ i))⟫_ℂ‖
      ≤ entryBound α h ε (ringCount W₀ W (s * τ)) := by
  have hz : ∀ i ∈ S, zeta θ (q i) (Kt i) lay G (x₀ i) = q i - rot (θ (lay (x₀ i))) (Kt i) :=
    fun i hi ↦ by simp [zeta, hx₀ i hi, rot_zero]
  have hmain := w_truncation_lemma_sharp (b := b) (E := E) (W₀ := W₀) S w hw hsum D V q Kt x₀ hH
    (fun i hi ↦ by
      rcases hKt i hi with h1 | h1
      · rw [h1]
        exact K_mem_hexK b₁ b₂
      · rw [h1]
        exact K'_mem_hexK b₁ b₂)
    (hexK_sep b₁ b₂ hb h12) hh hε hεh hα hs hτ hWω
    (fun i hi ↦ site_blocks_of_spectrum (hH i hi) (by positivity) U hU (hH1 i hi))
    (fun i hi ↦ zero_label_dichotomy b₁ b₂ hb h12 θ lay G (x₀ i) (hx₀ i hi) (q i) (Kt i)
      (hq i hi) (hc₁ i hi).1 (hc₁ i hi).2 (hc₂ i hi).1 (hc₂ i hi).2 hWω (hmin i hi))
  have hfilter : (S.filter fun i ↦ ‖q i - rot (θ (lay (x₀ i))) (Kt i)‖ < W)
      = S.filter fun i ↦ ‖zeta θ (q i) (Kt i) lay G (x₀ i)‖ < W :=
    Finset.filter_congr fun i hi ↦ by rw [hz i hi]
  rw [hfilter]
  exact hmain

end SharpLemma

end WTruncation
