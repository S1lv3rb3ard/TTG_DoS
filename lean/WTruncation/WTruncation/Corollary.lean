import WTruncation.Layerconnect
import WTruncation.Hexagonal

/-!
# Corollary S1.1 and the statements on `M_j(μ)` and `𝔲_j`

* `norm_shift_le`, `norm_shift_attained`: the norm of the matrix
  `[(B_k - B_j) B_k⁻¹, (B_l - B_j) B_l⁻¹] = [I - Rot(θ_j - θ_k), I - Rot(θ_j - θ_l)]` is
  `𝔲_j = 2 √(sin²((θ_j - θ_k)/2) + sin²((θ_j - θ_l)/2))`.
* `Mmax_le`: `M_j(μ) ≤ 𝔲_j μ` (second line of (S1.8)).
* `Mmax_eq`, `Mmax_eq_beta`: if `√3 ‖K‖ ≤ μ < √6 ‖K‖`, then `M_j(μ) = √3 β_{j,max}` (the statement
  after Theorem S1.4, verified at the end of Section S2.4).
* `layerconnect_simple`: Theorem S1.4 with (S1.11) in the form
  `W_j ≤ (√3/2)(‖K‖ - β_{j,max})`.
* `cor_connect`: **Corollary S1.1**.
-/

namespace WTruncation

open Relation

variable {ι : Type*}

/-- `𝔲_j = ‖[(B_k - B_j) B_k⁻¹, (B_l - B_j) B_l⁻¹]‖₂`, in closed form. -/
noncomputable def uNorm (θ : ι → ℝ) (j k l : ι) : ℝ :=
  2 * Real.sqrt (Real.sin ((θ j - θ k) / 2) ^ 2 + Real.sin ((θ j - θ l) / 2) ^ 2)

/-- Upper bound for the matrix `[I - Rot(φ_k), I - Rot(φ_l)]`. -/
theorem norm_shift_le (φk φl : ℝ) (u v : ℂ) :
    ‖(u - rot φk u) + (v - rot φl v)‖
      ≤ 2 * Real.sqrt (Real.sin (φk / 2) ^ 2 + Real.sin (φl / 2) ^ 2)
        * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have t := norm_add_le (u - rot φk u) (v - rot φl v)
  rw [norm_sub_rot, norm_sub_rot] at t
  have cs : |Real.sin (φk / 2)| * ‖u‖ + |Real.sin (φl / 2)| * ‖v‖
      ≤ Real.sqrt (Real.sin (φk / 2) ^ 2 + Real.sin (φl / 2) ^ 2)
        * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    rw [← sq_abs (Real.sin (φk / 2)), ← sq_abs (Real.sin (φl / 2))]
    nlinarith [sq_nonneg (|Real.sin (φk / 2)| * ‖v‖ - |Real.sin (φl / 2)| * ‖u‖)]
  linarith

/-- The bound of `norm_shift_le` is attained: the number `2 √(sin²(φ_k/2) + sin²(φ_l/2))` is the
norm of the matrix `[I - Rot(φ_k), I - Rot(φ_l)]`. -/
theorem norm_shift_attained (φk φl : ℝ) :
    ∃ u v : ℂ, (u ≠ 0 ∨ v ≠ 0) ∧ ‖(u - rot φk u) + (v - rot φl v)‖
      = 2 * Real.sqrt (Real.sin (φk / 2) ^ 2 + Real.sin (φl / 2) ^ 2)
        * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hk := norm_sub_rot φk 1
  have hl := norm_sub_rot φl 1
  have hone : ‖(1 : ℂ)‖ = 1 := by
    rw [← Complex.ofReal_one, Complex.norm_real]
    norm_num
  rw [hone, mul_one] at hk hl
  have hsum : ‖(1 : ℂ) - rot φk 1‖ ^ 2 + ‖(1 : ℂ) - rot φl 1‖ ^ 2
      = 4 * (Real.sin (φk / 2) ^ 2 + Real.sin (φl / 2) ^ 2) := by
    rw [hk, hl, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have hX : 0 ≤ Real.sin (φk / 2) ^ 2 + Real.sin (φl / 2) ^ 2 := by positivity
  by_cases h0 : (1 : ℂ) - rot φk 1 = 0 ∧ (1 : ℂ) - rot φl 1 = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    have hz : Real.sin (φk / 2) ^ 2 + Real.sin (φl / 2) ^ 2 = 0 := by
      rw [h0.1, h0.2] at hsum
      simp at hsum
      linarith
    rw [hz, h0.1]
    simp [rot]
  · refine ⟨(starRingEnd ℂ) (1 - rot φk 1), (starRingEnd ℂ) (1 - rot φl 1), ?_, ?_⟩
    · by_contra hc
      push Not at hc
      apply h0
      exact ⟨(map_eq_zero (starRingEnd ℂ)).mp hc.1, (map_eq_zero (starRingEnd ℂ)).mp hc.2⟩
    · have e : ((starRingEnd ℂ) (1 - rot φk 1) - rot φk ((starRingEnd ℂ) (1 - rot φk 1)))
          + ((starRingEnd ℂ) (1 - rot φl 1) - rot φl ((starRingEnd ℂ) (1 - rot φl 1)))
          = ((‖(1 : ℂ) - rot φk 1‖ ^ 2 + ‖(1 : ℂ) - rot φl 1‖ ^ 2 : ℝ) : ℂ) := by
        have e1 : ∀ φ : ℝ, (starRingEnd ℂ) (1 - rot φ 1) - rot φ ((starRingEnd ℂ) (1 - rot φ 1))
            = ((‖(1 : ℂ) - rot φ 1‖ ^ 2 : ℝ) : ℂ) := by
          intro φ
          rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
          unfold rot
          ring
        rw [e1, e1]
        push_cast
        ring
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), Complex.norm_conj,
        Complex.norm_conj, hsum]
      have h4 : Real.sqrt (4 * (Real.sin (φk / 2) ^ 2 + Real.sin (φl / 2) ^ 2))
          = 2 * Real.sqrt (Real.sin (φk / 2) ^ 2 + Real.sin (φl / 2) ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [h4]
      have := Real.mul_self_sqrt hX
      nlinarith

/-- `M_j(μ) ≤ 𝔲_j μ`, see (S1.8). -/
theorem Mmax_le (θ : ι → ℝ) (b : ℂ) (j k l : ι) (μ : ℝ) (hμ : 0 ≤ μ) :
    Mmax θ b j k l μ ≤ uNorm θ j k l * μ := by
  have hne : (Mset θ b j k l μ).Nonempty := by
    refine ⟨_, 0, 0, ?_, rfl⟩
    simpa [latVec_eq, eis_zero] using hμ
  apply csSup_le hne
  rintro r ⟨n, n', h, rfl⟩
  have h1 := norm_shift_le (θ j - θ k) (θ j - θ l) (latVec θ b k n) (latVec θ b l n')
  have h2 : 0 ≤ 2 * Real.sqrt (Real.sin ((θ j - θ k) / 2) ^ 2 + Real.sin ((θ j - θ l) / 2) ^ 2) := by
    positivity
  unfold uNorm
  exact h1.trans (mul_le_mul_of_nonneg_left h h2)

/-- If `√3 ‖K‖ ≤ μ < √6 ‖K‖` (that is, `‖b‖ ≤ μ < √2 ‖b‖`), the only steps of `𝔡_jj`-length at
most `μ` are steps in `𝒮_j` in one of the two layers, and `M_j(μ) = max(‖B_k - B_j‖, ‖B_l - B_j‖)`. -/
theorem Mmax_eq (θ : ι → ℝ) (b : ℂ) (j k l : ι) (μ : ℝ) (hb : b ≠ 0) (h1 : ‖b‖ ≤ μ)
    (h2 : μ < Real.sqrt 2 * ‖b‖) :
    Mmax θ b j k l μ = max ‖Bcol θ b k - Bcol θ b j‖ ‖Bcol θ b l - Bcol θ b j‖ := by
  have hS : ((1, 0) : ℤ × ℤ) ∈ S := by simp [S]
  apply IsGreatest.csSup_eq
  constructor
  · rcases le_total ‖Bcol θ b k - Bcol θ b j‖ ‖Bcol θ b l - Bcol θ b j‖ with h | h
    · rw [max_eq_right h]
      refine ⟨0, (1, 0), ?_, ?_⟩
      · rw [latVec_eq, latVec_eq, eis_zero, mul_zero, norm_zero, zero_pow two_ne_zero, zero_add,
          Real.sqrt_sq (norm_nonneg _), Complex.norm_mul, norm_eis_of_mem_S hS, mul_one, norm_Bcol]
        exact h1
      · rw [shift_latVec, shift_latVec, eis_zero, mul_zero, zero_add, Complex.norm_mul,
          norm_eis_of_mem_S hS, mul_one]
    · rw [max_eq_left h]
      refine ⟨(1, 0), 0, ?_, ?_⟩
      · rw [latVec_eq, latVec_eq, eis_zero, mul_zero, norm_zero, zero_pow two_ne_zero, add_zero,
          Real.sqrt_sq (norm_nonneg _), Complex.norm_mul, norm_eis_of_mem_S hS, mul_one, norm_Bcol]
        exact h1
      · rw [shift_latVec, shift_latVec, eis_zero, mul_zero, add_zero, Complex.norm_mul,
          norm_eis_of_mem_S hS, mul_one]
  · rintro r ⟨n, n', h, rfl⟩
    rw [shift_latVec, shift_latVec]
    rw [latVec_eq, latVec_eq] at h
    have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
    have hsq : ‖Bcol θ b k * eis n‖ ^ 2 + ‖Bcol θ b l * eis n'‖ ^ 2 ≤ μ ^ 2 := by
      have hnn : 0 ≤ ‖Bcol θ b k * eis n‖ ^ 2 + ‖Bcol θ b l * eis n'‖ ^ 2 := by positivity
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rwa [Real.sq_sqrt hnn] at this
    have hμ2 : μ ^ 2 < 2 * ‖b‖ ^ 2 := by
      have := pow_lt_pow_left₀ h2 (le_trans (norm_nonneg b) h1) two_ne_zero
      rwa [mul_pow, Real.sq_sqrt (by norm_num)] at this
    have e1 : ‖Bcol θ b k * eis n‖ ^ 2 = ‖b‖ ^ 2 * (qf n : ℝ) := by
      rw [Complex.norm_mul, mul_pow, norm_Bcol, sq_norm_eis]
    have e2 : ‖Bcol θ b l * eis n'‖ ^ 2 = ‖b‖ ^ 2 * (qf n' : ℝ) := by
      rw [Complex.norm_mul, mul_pow, norm_Bcol, sq_norm_eis]
    have hq : (qf n : ℝ) + (qf n' : ℝ) < 2 := by
      have hb2 : 0 < ‖b‖ ^ 2 := by positivity
      rw [e1, e2] at hsq
      by_contra hc
      push Not at hc
      nlinarith
    have hqi : qf n + qf n' < 2 := by exact_mod_cast hq
    have hn0 := qf_nonneg n
    have hn0' := qf_nonneg n'
    have hle1 : ∀ m : ℤ × ℤ, qf m ≤ 1 → ‖eis m‖ ≤ 1 := by
      intro m hm
      have h3 : ‖eis m‖ ^ 2 ≤ 1 := by rw [sq_norm_eis]; exact_mod_cast hm
      by_contra hc
      push Not at hc
      nlinarith [norm_nonneg (eis m)]
    have hcase : (qf n = 0 ∧ qf n' ≤ 1) ∨ (qf n' = 0 ∧ qf n ≤ 1) := by omega
    rcases hcase with ⟨h0, h1'⟩ | ⟨h0, h1'⟩
    · rw [(qf_eq_zero_iff n).mp h0, eis_zero, mul_zero, zero_add, Complex.norm_mul]
      calc ‖Bcol θ b l - Bcol θ b j‖ * ‖eis n'‖ ≤ ‖Bcol θ b l - Bcol θ b j‖ * 1 :=
            mul_le_mul_of_nonneg_left (hle1 n' h1') (norm_nonneg _)
        _ = ‖Bcol θ b l - Bcol θ b j‖ := mul_one _
        _ ≤ _ := le_max_right _ _
    · rw [(qf_eq_zero_iff n').mp h0, eis_zero, mul_zero, add_zero, Complex.norm_mul]
      calc ‖Bcol θ b k - Bcol θ b j‖ * ‖eis n‖ ≤ ‖Bcol θ b k - Bcol θ b j‖ * 1 :=
            mul_le_mul_of_nonneg_left (hle1 n h1') (norm_nonneg _)
        _ = ‖Bcol θ b k - Bcol θ b j‖ := mul_one _
        _ ≤ _ := le_max_left _ _

/-- The statement after Theorem S1.4: if `√3 ‖K‖₂ ≤ μ_j < √6 ‖K‖₂`, then
`M_j(μ_j) = √3 β_{j,max}`. -/
theorem Mmax_eq_beta (θ : ι → ℝ) (b : ℂ) (j k l : ι) (μ : ℝ) (hb : b ≠ 0)
    (h1 : Real.sqrt 3 * ‖Kpt b‖ ≤ μ) (h2 : μ < Real.sqrt 6 * ‖Kpt b‖) :
    Mmax θ b j k l μ = Real.sqrt 3 * max (beta θ b j k) (beta θ b j l) := by
  have h3 := sqrt3_pos
  have e3 : Real.sqrt 3 * ‖Kpt b‖ = ‖b‖ := by
    rw [norm_Kpt]
    field_simp
  have e6 : Real.sqrt 6 * ‖Kpt b‖ = Real.sqrt 2 * ‖b‖ := by
    rw [norm_Kpt, show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
    field_simp
  rw [e3] at h1
  rw [e6] at h2
  rw [Mmax_eq θ b j k l μ hb h1 h2, beta_eq_Bcol, beta_eq_Bcol, max_div_div_right h3.le]
  field_simp

/-- **Theorem S1.4 in the form stated after it**: for `√3 ‖K‖₂ ≤ μ_j < √6 ‖K‖₂`, condition
(S1.11) reads `W_j ≤ (√3/2)(‖K‖₂ - β_{j,max})`. -/
theorem layerconnect_simple (θ : ι → ℝ) (b q Kt : ℂ) (j k l : ι) (W μ : ℝ) (hb : b ≠ 0)
    (hk : Real.sin ((θ k - θ j) / 2) ≠ 0) (hl : Real.sin ((θ l - θ j) / 2) ≠ 0)
    (hK : Kt = Kpt b ∨ Kt = Kpt' b) (hq : ‖q - rot (θ j) Kt‖ < W)
    (hW : W < ‖Kpt b‖ / 2)
    (hμ1 : Real.sqrt 3 * ‖Kpt b‖ ≤ μ) (hμ2 : μ < Real.sqrt 6 * ‖Kpt b‖)
    (h2 : min (beta θ b j k) (beta θ b j l)
      + Real.sqrt 3 / 2 * max (beta θ b j k) (beta θ b j l) < W)
    (h3 : W ≤ Real.sqrt 3 / 2 * (‖Kpt b‖ - max (beta θ b j k) (beta θ b j l))) :
    Reach (windowM θ b q Kt j k l W) (distM θ b k l) μ 0 = windowM θ b q Kt j k l W ∧
      windowM θ b q Kt j k l W = Reach (selectionM θ b q Kt j k l W) (distM θ b k l) μ 0 := by
  have h3' := sqrt3_pos
  have hKK : ‖rot (θ j) (Kpt b) - rot (θ j) (Kpt' b)‖ = ‖Kpt b‖ := by
    rw [← rot_sub, norm_rot, norm_Kpt_sub_Kpt', norm_Kpt]
  have e3 : Real.sqrt 3 * ‖Kpt b‖ = ‖b‖ := by
    rw [norm_Kpt]
    field_simp
  apply layerconnect θ b q Kt j k l W μ hb hk hl hK hq
  · rwa [hKK]
  · intro s hs
    rw [latVec_eq, latVec_eq, Complex.norm_mul, Complex.norm_mul, norm_eis_of_mem_S hs, mul_one,
      mul_one, norm_Bcol, norm_Bcol, ← e3]
    exact ⟨hμ1, hμ1⟩
  · exact h2
  · rw [hKK, Mmax_eq_beta θ b j k l μ hb hμ1 hμ2]
    linarith

open Classical in
/-- `K̃` for layer `j`: the one of `K`, `K'` whose copy in layer `j` is within `W` of `q`. -/
noncomputable def Ktilde (θ : ι → ℝ) (b q : ℂ) (W : ℝ) (j : ι) : ℂ :=
  if ‖q - rot (θ j) (Kpt b)‖ < W then Kpt b else Kpt' b

/-- The set `J` of layers `j` with `q ∈ B_W(K_j) ∪ B_W(K_j')`. -/
def nearLayers (θ : ι → ℝ) (b q : ℂ) (W : ℝ) : Set ι :=
  {j | ‖q - rot (θ j) (Kpt b)‖ < W ∨ ‖q - rot (θ j) (Kpt' b)‖ < W}

theorem Ktilde_spec (θ : ι → ℝ) (b q : ℂ) (W : ℝ) {j : ι} (hj : j ∈ nearLayers θ b q W) :
    (Ktilde θ b q W j = Kpt b ∨ Ktilde θ b q W j = Kpt' b) ∧
      ‖q - rot (θ j) (Ktilde θ b q W j)‖ < W := by
  unfold Ktilde
  split_ifs with h
  · exact ⟨Or.inl rfl, h⟩
  · exact ⟨Or.inr rfl, hj.resolve_left h⟩

/-- **Corollary S1.1** (`cor:connect`). The layers other than `j` are `kk j` and `ll j`. If the
conditions of Theorem S1.4 hold for every layer with common `W` and `μ` (this is what the maxima
and minima over `j` in (S1.12) express), then for every layer `j` of the set `J`, the
window `𝒲_j^*(q, W)` is `(μ, 𝔡_jj)`-connected relative to `0`, and
`⋃_{j ∈ J} 𝒲_j^*(q, W) = ⋃_{j ∈ J} Λ^*_{μ 𝔡_jj}(q, W)`. -/
theorem cor_connect (θ : ι → ℝ) (b q : ℂ) (kk ll : ι → ι) (W μ : ℝ) (hb : b ≠ 0)
    (hk : ∀ j, Real.sin ((θ (kk j) - θ j) / 2) ≠ 0)
    (hl : ∀ j, Real.sin ((θ (ll j) - θ j) / 2) ≠ 0)
    (h2 : ∀ j, min (beta θ b j (kk j)) (beta θ b j (ll j))
      + Real.sqrt 3 / 2 * max (beta θ b j (kk j)) (beta θ b j (ll j)) < W)
    (hW : ∀ j, W < ‖rot (θ j) (Kpt b) - rot (θ j) (Kpt' b)‖ / 2)
    (hμ : ∀ j, ∀ s ∈ S, ‖latVec θ b (kk j) s‖ ≤ μ ∧ ‖latVec θ b (ll j) s‖ ≤ μ)
    (h3 : ∀ j, 2 * W + Mmax θ b j (kk j) (ll j) μ
      ≤ Real.sqrt 3 * ‖rot (θ j) (Kpt b) - rot (θ j) (Kpt' b)‖) :
    (∀ j ∈ nearLayers θ b q W,
      Reach (windowM θ b q (Ktilde θ b q W j) j (kk j) (ll j) W) (distM θ b (kk j) (ll j)) μ 0
        = windowM θ b q (Ktilde θ b q W j) j (kk j) (ll j) W) ∧
    (⋃ j ∈ nearLayers θ b q W,
        {y : ι × Idx | y.1 = j ∧ y.2 ∈ windowM θ b q (Ktilde θ b q W j) j (kk j) (ll j) W})
      = ⋃ j ∈ nearLayers θ b q W,
        {y : ι × Idx | y.1 = j ∧ y.2 ∈ Reach (selectionM θ b q (Ktilde θ b q W j) j (kk j) (ll j) W)
          (distM θ b (kk j) (ll j)) μ 0} := by
  have key : ∀ j ∈ nearLayers θ b q W,
      Reach (windowM θ b q (Ktilde θ b q W j) j (kk j) (ll j) W) (distM θ b (kk j) (ll j)) μ 0
        = windowM θ b q (Ktilde θ b q W j) j (kk j) (ll j) W ∧
      windowM θ b q (Ktilde θ b q W j) j (kk j) (ll j) W
        = Reach (selectionM θ b q (Ktilde θ b q W j) j (kk j) (ll j) W)
          (distM θ b (kk j) (ll j)) μ 0 := by
    intro j hj
    obtain ⟨hK, hq⟩ := Ktilde_spec θ b q W hj
    exact layerconnect θ b q (Ktilde θ b q W j) j (kk j) (ll j) W μ hb (hk j) (hl j) hK hq (hW j)
      (hμ j) (h2 j) (h3 j)
  refine ⟨fun j hj ↦ (key j hj).1, ?_⟩
  apply Set.iUnion₂_congr
  intro j hj
  rw [← (key j hj).2]

/-- For `W < ω_j`, a `W`-ball about one of `K_j`, `K_j'` does not meet the `W`-ball about the
other: the point `K̃` of Theorem S1.4 is the one of the two that is closest to `q`. -/
theorem lt_norm_sub_other (θ : ι → ℝ) (b q : ℂ) (j : ι) (W : ℝ)
    (hW : W < ‖rot (θ j) (Kpt b) - rot (θ j) (Kpt' b)‖ / 2) :
    (‖q - rot (θ j) (Kpt b)‖ < W → W < ‖q - rot (θ j) (Kpt' b)‖) ∧
      (‖q - rot (θ j) (Kpt' b)‖ < W → W < ‖q - rot (θ j) (Kpt b)‖) := by
  have e : rot (θ j) (Kpt b) - rot (θ j) (Kpt' b)
      = (q - rot (θ j) (Kpt' b)) - (q - rot (θ j) (Kpt b)) := by ring
  have t := norm_sub_le (q - rot (θ j) (Kpt' b)) (q - rot (θ j) (Kpt b))
  rw [← e] at t
  constructor <;> intro h <;> linarith

/-- The consequence of Assumption 2.3 that the proof of Theorem S1.4 uses (Lemma S2.2 (i)): if
`G_j + G_t = 0` with `G_j ∈ ℛ_j^*`, `G_t ∈ ℛ_t^*` forces `G_j = G_t = 0`, then `β_{jt} > 0`, that
is, `sin((θ_t - θ_j)/2) ≠ 0`. -/
theorem sin_ne_zero_of_incommensurate (θ : ι → ℝ) (b : ℂ) (j t : ι) (hb : b ≠ 0)
    (hinc : ∀ m n : ℤ × ℤ, latVec θ b j m + latVec θ b t n = 0 →
      latVec θ b j m = 0 ∧ latVec θ b t n = 0) :
    Real.sin ((θ t - θ j) / 2) ≠ 0 := by
  intro hs
  have h0 := norm_Bcol_sub θ b j t
  rw [hs, abs_zero, mul_zero, zero_mul, norm_eq_zero, sub_eq_zero] at h0
  have h1 : latVec θ b j (1, 0) + latVec θ b t (-1, 0) = 0 := by
    rw [latVec_eq, latVec_eq, h0]
    simp [eis]
  have h2 := (hinc (1, 0) (-1, 0) h1).1
  rw [latVec_eq] at h2
  have h3 : Bcol θ b j = 0 := by simpa [eis] using h2
  have h4 := norm_Bcol θ b j
  rw [h3, norm_zero] at h4
  exact hb (norm_eq_zero.mp h4.symm)

/-- `β_{jt} > 0` if `sin((θ_t - θ_j)/2) ≠ 0` (Lemma S2.2 (i)). -/
theorem beta_pos (θ : ι → ℝ) (b : ℂ) (j t : ι) (hb : b ≠ 0)
    (ht : Real.sin ((θ t - θ j) / 2) ≠ 0) : 0 < beta θ b j t := by
  rw [beta_eq, norm_Kpt]
  have h1 := abs_pos.mpr ht
  have h2 : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have h3 := sqrt3_pos
  positivity

/-- For `b = c (3 - √3 i)`, the first column of the matrix `B` of the manuscript (`c = 2π/3a`),
`b ω` is its second column `c (0, 2√3)`. -/
theorem manuscript_b_mul_ω (c : ℝ) :
    (⟨3 * c, -(Real.sqrt 3 * c)⟩ : ℂ) * ω = ⟨0, 2 * Real.sqrt 3 * c⟩ := by
  apply Complex.ext
  · simp only [Complex.mul_re, ω_re, ω_im]
    linear_combination (c / 2) * sqrt3_mul_self
  · simp only [Complex.mul_im, ω_re, ω_im]
    ring

/-- For `b = c (3 - √3 i)`: `Kpt b = K = 2c (1, 0) = (4π/3a)(1, 0)`. -/
theorem manuscript_Kpt (c : ℝ) : Kpt (⟨3 * c, -(Real.sqrt 3 * c)⟩ : ℂ) = ⟨2 * c, 0⟩ := by
  have h : Kpt (⟨3 * c, -(Real.sqrt 3 * c)⟩ : ℂ)
      = (2 * (⟨3 * c, -(Real.sqrt 3 * c)⟩ : ℂ) + (⟨3 * c, -(Real.sqrt 3 * c)⟩ : ℂ) * ω) / 3 := by
    unfold Kpt
    ring
  rw [h, manuscript_b_mul_ω, manuscript_K]

/-- For `b = c (3 - √3 i)`: `Kpt' b = K' = c (1, √3) = (2π/3a)(1, √3)`. -/
theorem manuscript_Kpt' (c : ℝ) :
    Kpt' (⟨3 * c, -(Real.sqrt 3 * c)⟩ : ℂ) = ⟨c, Real.sqrt 3 * c⟩ := by
  have h : Kpt' (⟨3 * c, -(Real.sqrt 3 * c)⟩ : ℂ)
      = ((⟨3 * c, -(Real.sqrt 3 * c)⟩ : ℂ) + 2 * ((⟨3 * c, -(Real.sqrt 3 * c)⟩ : ℂ) * ω)) / 3 := by
    unfold Kpt'
    ring
  rw [h, manuscript_b_mul_ω, manuscript_K']

end WTruncation
