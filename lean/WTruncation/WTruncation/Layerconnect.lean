import WTruncation.Connect
import WTruncation.Hop

/-!
# Theorem S1.4 and Corollary S1.1 in the notation of the manuscript

The plane is `ℂ`, `θ : ι → ℝ` are the twist angles, and the unrotated reciprocal lattice is
`b (ℤ + ℤ ω)` with `b ≠ 0` (for the manuscript `b = (2π/3a)(3 - √3 i)`).

* `latVec θ b t m = Rot(θ_t) (b (m₁ + m₂ ω))` is the vector `B_t m` of `ℛ_t^*`.
* `Kpt b`, `Kpt' b` are the points `K`, `K'` of the unrotated layer; `K_t = Rot(θ_t) K`.
* `beta θ b j t = ‖K_j - K_t‖₂` is `β_{jt}`; `beta_eq` is equation (S1.7).
* `windowM` is `𝒲_j^*(q, W_j)` of (2.58), written with the shifted momentum `shifted` of `Hop.lean`.
* `selectionM` is `λ_j(q, W_j)`, `distM` is `𝔡_jj`, `Mmax` is `M_j(μ)` of (S1.8).
* `layerconnect` is **Theorem S1.4**; `cor_connect` is **Corollary S1.1**.
* `Mmax_le`, `Mmax_eq`: the bound `M_j(μ) ≤ 𝔲_j μ` and the value of `M_j(μ)` for
  `√3 ‖K‖ ≤ μ < √6 ‖K‖`.

The only consequence of Assumption 2.3 (incommensurability) that the proof uses is
`β_{jk} > 0` and `β_{jl} > 0`, that is, `sin((θ_t - θ_j)/2) ≠ 0`; these are the hypotheses
`hk`, `hl`.
-/

namespace WTruncation

open Relation

variable {ι : Type*}

/-- `G = B_t m`: the vector of `ℛ_t^*` with integer coordinates `m`. -/
noncomputable def latVec (θ : ι → ℝ) (b : ℂ) (t : ι) (m : ℤ × ℤ) : ℂ := rot (θ t) (b * eis m)

/-- The first column of `B_t = Rot(θ_t) B`, as a complex number. -/
noncomputable def Bcol (θ : ι → ℝ) (b : ℂ) (t : ι) : ℂ := rot (θ t) b

theorem latVec_eq (θ : ι → ℝ) (b : ℂ) (t : ι) (m : ℤ × ℤ) :
    latVec θ b t m = Bcol θ b t * eis m := by
  unfold latVec Bcol rot
  ring

theorem norm_Bcol (θ : ι → ℝ) (b : ℂ) (t : ι) : ‖Bcol θ b t‖ = ‖b‖ := norm_rot _ _

/-- `‖B_t - B_j‖ = 2 |sin((θ_t - θ_j)/2)| ‖b‖` (Lemma S2.2 (i)). -/
theorem norm_Bcol_sub (θ : ι → ℝ) (b : ℂ) (j t : ι) :
    ‖Bcol θ b t - Bcol θ b j‖ = 2 * |Real.sin ((θ t - θ j) / 2)| * ‖b‖ := by
  have h := norm_sub_rot (θ t - θ j) (rot (θ j) b)
  rw [rot_rot, sub_add_cancel, norm_rot] at h
  rw [norm_sub_rev]
  exact h

theorem norm_two_add_ω : ‖(2 : ℂ) + ω‖ = Real.sqrt 3 := by
  have h := sq_norm_real_comb 2 1
  norm_num at h
  rw [← Real.sqrt_sq (norm_nonneg ((2 : ℂ) + ω)), h]

theorem norm_one_sub_ω : ‖(1 : ℂ) - ω‖ = Real.sqrt 3 := by
  have h := sq_norm_real_comb 1 (-1)
  norm_num at h
  have e : (1 : ℂ) - ω = 1 + -ω := by ring
  rw [← Real.sqrt_sq (norm_nonneg ((1 : ℂ) - ω)), e, h]

/-- `‖K‖ = ‖b‖ / √3`. -/
theorem norm_Kpt (B : ℂ) : ‖Kpt B‖ = ‖B‖ / Real.sqrt 3 := by
  unfold Kpt
  rw [Complex.norm_div, Complex.norm_mul, norm_two_add_ω]
  have h3 : ‖(3 : ℂ)‖ = 3 := by simp
  rw [h3, div_eq_div_iff (by norm_num) sqrt3_ne_zero]
  linear_combination ‖B‖ * sqrt3_mul_self

theorem Kpt_sub (B₁ B₂ : ℂ) : Kpt B₁ - Kpt B₂ = Kpt (B₁ - B₂) := by
  unfold Kpt
  ring

/-- `‖K - K'‖ = ‖b‖ / √3 = ‖K‖`. -/
theorem norm_Kpt_sub_Kpt' (B : ℂ) : ‖Kpt B - Kpt' B‖ = ‖B‖ / Real.sqrt 3 := by
  have e : Kpt B - Kpt' B = B * (1 - ω) / 3 := by
    unfold Kpt Kpt'
    ring
  rw [e, Complex.norm_div, Complex.norm_mul, norm_one_sub_ω]
  have h3 : ‖(3 : ℂ)‖ = 3 := by simp
  rw [h3, div_eq_div_iff (by norm_num) sqrt3_ne_zero]
  linear_combination ‖B‖ * sqrt3_mul_self

theorem rot_Kpt (φ : ℝ) (B : ℂ) : rot φ (Kpt B) = Kpt (rot φ B) := by
  unfold rot Kpt
  ring

theorem rot_Kpt' (φ : ℝ) (B : ℂ) : rot φ (Kpt' B) = Kpt' (rot φ B) := by
  unfold rot Kpt'
  ring

/-- `β_{jt} = ‖K_j - K_t‖₂`. -/
noncomputable def beta (θ : ι → ℝ) (b : ℂ) (j t : ι) : ℝ :=
  ‖rot (θ j) (Kpt b) - rot (θ t) (Kpt b)‖

theorem beta_eq_Bcol (θ : ι → ℝ) (b : ℂ) (j t : ι) :
    beta θ b j t = ‖Bcol θ b t - Bcol θ b j‖ / Real.sqrt 3 := by
  unfold beta
  rw [rot_Kpt, rot_Kpt, Kpt_sub, norm_Kpt, norm_sub_rev]
  rfl

/-- Equation (S1.7): `β_{jt} = 2 |sin((θ_t - θ_j)/2)| ‖K‖₂`. -/
theorem beta_eq (θ : ι → ℝ) (b : ℂ) (j t : ι) :
    beta θ b j t = 2 * |Real.sin ((θ t - θ j) / 2)| * ‖Kpt b‖ := by
  rw [beta_eq_Bcol, norm_Bcol_sub, norm_Kpt]
  ring

/-- `(B_k - B_j) B_k⁻¹ G_k = (B_k - B_j) m` for `G_k = B_k m`. -/
theorem shift_latVec (θ : ι → ℝ) (b : ℂ) (j k : ι) (n : ℤ × ℤ) :
    latVec θ b k n - rot (θ j - θ k) (latVec θ b k n) = (Bcol θ b k - Bcol θ b j) * eis n := by
  unfold latVec Bcol
  rw [rot_rot, sub_add_cancel]
  unfold rot
  ring

/-- The shifted momentum of (2.58) is `z(m, m')`. -/
theorem shifted_eq_zmom (θ : ι → ℝ) (b q Kt : ℂ) (j k l : ι) (x : Idx) :
    shifted θ q Kt j k l (latVec θ b k x.1) (latVec θ b l x.2)
      = zmom (Bcol θ b j) (Bcol θ b k) (Bcol θ b l) (q - rot (θ j) Kt) x := by
  unfold shifted zmom
  rw [shift_latVec, shift_latVec]

/-- The window `𝒲_j^*(q, W_j)` of (2.58): the indices whose shifted momentum is shorter than
`W_j`. Here `K̃_j = Rot(θ_j) Kt`. -/
def windowM (θ : ι → ℝ) (b q Kt : ℂ) (j k l : ι) (W : ℝ) : Set Idx :=
  {x | ‖shifted θ q Kt j k l (latVec θ b k x.1) (latVec θ b l x.2)‖ < W}

/-- The momentum window selection `λ_j(q, W_j)`. -/
def selectionM (θ : ι → ℝ) (b q Kt : ℂ) (j k l : ι) (W : ℝ) : Set Idx :=
  {x | ‖red (Bcol θ b j) (q + latVec θ b k x.1 + latVec θ b l x.2) - rot (θ j) Kt‖ < W}

/-- The pseudometric `𝔡_jj`. -/
noncomputable def distM (θ : ι → ℝ) (b : ℂ) (k l : ι) (x x' : Idx) : ℝ :=
  Real.sqrt (‖latVec θ b k x.1 - latVec θ b k x'.1‖ ^ 2
    + ‖latVec θ b l x.2 - latVec θ b l x'.2‖ ^ 2)

/-- The set whose maximum is `M_j(μ)` in (S1.8). -/
def Mset (θ : ι → ℝ) (b : ℂ) (j k l : ι) (μ : ℝ) : Set ℝ :=
  {r | ∃ n n' : ℤ × ℤ, Real.sqrt (‖latVec θ b k n‖ ^ 2 + ‖latVec θ b l n'‖ ^ 2) ≤ μ ∧
    r = ‖(latVec θ b k n - rot (θ j - θ k) (latVec θ b k n))
      + (latVec θ b l n' - rot (θ j - θ l) (latVec θ b l n'))‖}

/-- `M_j(μ)` of (S1.8). -/
noncomputable def Mmax (θ : ι → ℝ) (b : ℂ) (j k l : ι) (μ : ℝ) : ℝ := sSup (Mset θ b j k l μ)

theorem windowM_eq (θ : ι → ℝ) (b q Kt : ℂ) (j k l : ι) (W : ℝ) :
    windowM θ b q Kt j k l W
      = window (Bcol θ b j) (Bcol θ b k) (Bcol θ b l) (q - rot (θ j) Kt) W := by
  ext x
  show ‖shifted θ q Kt j k l (latVec θ b k x.1) (latVec θ b l x.2)‖ < W ↔
    ‖zmom (Bcol θ b j) (Bcol θ b k) (Bcol θ b l) (q - rot (θ j) Kt) x‖ < W
  rw [shifted_eq_zmom]

theorem selectionM_eq (θ : ι → ℝ) (b q Kt : ℂ) (j k l : ι) (W : ℝ) :
    selectionM θ b q Kt j k l W
      = selection (Bcol θ b j) (Bcol θ b k) (Bcol θ b l) q (rot (θ j) Kt) W := by
  ext x
  show ‖red (Bcol θ b j) (q + latVec θ b k x.1 + latVec θ b l x.2) - rot (θ j) Kt‖ < W ↔
    ‖red (Bcol θ b j) (q + Bcol θ b k * eis x.1 + Bcol θ b l * eis x.2) - rot (θ j) Kt‖ < W
  rw [latVec_eq, latVec_eq]

theorem distM_eq (θ : ι → ℝ) (b : ℂ) (k l : ι) :
    distM θ b k l = dist2 (Bcol θ b k) (Bcol θ b l) := by
  funext x x'
  simp only [distM, dist2, latVec_eq]

/-- A summand of the pair is bounded by the length of the pair. -/
theorem le_sqrt_add_sq (x y : ℝ) (hx : 0 ≤ x) : x ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
  have h := Real.abs_le_sqrt (show x ^ 2 ≤ x ^ 2 + y ^ 2 by nlinarith [sq_nonneg y])
  rwa [abs_of_nonneg hx] at h

/-- The set in (S1.8) is bounded, so that its supremum is an upper bound. -/
theorem bddAbove_Mset (θ : ι → ℝ) (b : ℂ) (j k l : ι) (μ : ℝ) : BddAbove (Mset θ b j k l μ) := by
  refine ⟨4 * μ, ?_⟩
  rintro r ⟨n, n', h, rfl⟩
  have h1 := norm_sub_rot (θ j - θ k) (latVec θ b k n)
  have h2 := norm_sub_rot (θ j - θ l) (latVec θ b l n')
  have s1 := Real.abs_sin_le_one ((θ j - θ k) / 2)
  have s2 := Real.abs_sin_le_one ((θ j - θ l) / 2)
  have g1 := le_sqrt_add_sq ‖latVec θ b k n‖ ‖latVec θ b l n'‖ (norm_nonneg _)
  have g2 := le_sqrt_add_sq ‖latVec θ b l n'‖ ‖latVec θ b k n‖ (norm_nonneg _)
  rw [add_comm] at g2
  have t := norm_add_le (latVec θ b k n - rot (θ j - θ k) (latVec θ b k n))
    (latVec θ b l n' - rot (θ j - θ l) (latVec θ b l n'))
  have p1 : 2 * |Real.sin ((θ j - θ k) / 2)| * ‖latVec θ b k n‖ ≤ 2 * ‖latVec θ b k n‖ := by
    nlinarith [norm_nonneg (latVec θ b k n), abs_nonneg (Real.sin ((θ j - θ k) / 2))]
  have p2 : 2 * |Real.sin ((θ j - θ l) / 2)| * ‖latVec θ b l n'‖ ≤ 2 * ‖latVec θ b l n'‖ := by
    nlinarith [norm_nonneg (latVec θ b l n'), abs_nonneg (Real.sin ((θ j - θ l) / 2))]
  linarith

/-- `M_j(μ)` bounds the change of the shifted momentum over steps of length at most `μ`. -/
theorem le_Mmax (θ : ι → ℝ) (b : ℂ) (j k l : ι) (μ : ℝ) (n n' : ℤ × ℤ)
    (h : Real.sqrt (‖Bcol θ b k * eis n‖ ^ 2 + ‖Bcol θ b l * eis n'‖ ^ 2) ≤ μ) :
    ‖(Bcol θ b k - Bcol θ b j) * eis n + (Bcol θ b l - Bcol θ b j) * eis n'‖
      ≤ Mmax θ b j k l μ := by
  apply le_csSup (bddAbove_Mset θ b j k l μ)
  refine ⟨n, n', ?_, ?_⟩
  · rw [latVec_eq, latVec_eq]
    exact h
  · rw [shift_latVec, shift_latVec]

/-- **Theorem S1.4** (`thm:layerconnect`). Let `β_{jk} > 0` and `β_{jl} > 0`, let
`K̃ ∈ {K_j, K_j'}` and `q ∈ B_{W_j}(K̃)`. If

* (S1.9) `W_j < ω_j = ½ ‖K_j - K_j'‖₂` and `μ_j ≥ max_{s ∈ 𝒮_j} ‖s‖₂`,
* (S1.10) `β_{j,min} + (√3/2) β_{j,max} < W_j`,
* (S1.11) `2 W_j + M_j(μ_j) ≤ √3 ‖K_j - K_j'‖₂`,

then `𝒲_j^*(q, W_j)` is `(μ_j, 𝔡_jj)`-connected relative to `0`, and
`𝒲_j^*(q, W_j) = Λ^*_{μ_j d_j}(q, W_j) = 𝒞_0^{μ_j}(λ_j(q, W_j), 𝔡_jj)`. -/
theorem layerconnect (θ : ι → ℝ) (b q Kt : ℂ) (j k l : ι) (W μ : ℝ) (hb : b ≠ 0)
    (hk : Real.sin ((θ k - θ j) / 2) ≠ 0) (hl : Real.sin ((θ l - θ j) / 2) ≠ 0)
    (hK : Kt = Kpt b ∨ Kt = Kpt' b) (hq : ‖q - rot (θ j) Kt‖ < W)
    (hW : W < ‖rot (θ j) (Kpt b) - rot (θ j) (Kpt' b)‖ / 2)
    (hμ : ∀ s ∈ S, ‖latVec θ b k s‖ ≤ μ ∧ ‖latVec θ b l s‖ ≤ μ)
    (h2 : min (beta θ b j k) (beta θ b j l)
      + Real.sqrt 3 / 2 * max (beta θ b j k) (beta θ b j l) < W)
    (h3 : 2 * W + Mmax θ b j k l μ
      ≤ Real.sqrt 3 * ‖rot (θ j) (Kpt b) - rot (θ j) (Kpt' b)‖) :
    Reach (windowM θ b q Kt j k l W) (distM θ b k l) μ 0 = windowM θ b q Kt j k l W ∧
      windowM θ b q Kt j k l W = Reach (selectionM θ b q Kt j k l W) (distM θ b k l) μ 0 := by
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hKK : ‖rot (θ j) (Kpt b) - rot (θ j) (Kpt' b)‖ = ‖Bcol θ b j‖ / Real.sqrt 3 := by
    rw [rot_Kpt, rot_Kpt', norm_Kpt_sub_Kpt']
    rfl
  have hBj : Bcol θ b j ≠ 0 := by
    rw [← norm_pos_iff, norm_Bcol]
    exact hnb
  have hne : ∀ t : ι, Real.sin ((θ t - θ j) / 2) ≠ 0 → Bcol θ b t ≠ Bcol θ b j := by
    intro t ht h
    have h0 := norm_Bcol_sub θ b j t
    rw [h, sub_self, norm_zero] at h0
    have : 0 < 2 * |Real.sin ((θ t - θ j) / 2)| * ‖b‖ := by
      have := abs_pos.mpr ht
      positivity
    linarith
  have hK' : rot (θ j) Kt = Kpt (Bcol θ b j) ∨ rot (θ j) Kt = Kpt' (Bcol θ b j) := by
    rcases hK with rfl | rfl
    · exact Or.inl (rot_Kpt _ _)
    · exact Or.inr (rot_Kpt' _ _)
  rw [windowM_eq, selectionM_eq, distM_eq]
  refine layerconnect_lattice (Bcol θ b j) (Bcol θ b k) (Bcol θ b l) q (rot (θ j) Kt) W μ
    (Mmax θ b j k l μ) hBj (hne k hk) (hne l hl) hK' hq ?_ ?_ ?_ (le_Mmax θ b j k l μ) ?_
  · rwa [hKK] at hW
  · intro s hs
    have := hμ s hs
    rwa [latVec_eq, latVec_eq] at this
  · rwa [beta_eq_Bcol, beta_eq_Bcol] at h2
  · rw [hKK] at h3
    have e : Real.sqrt 3 * (‖Bcol θ b j‖ / Real.sqrt 3) = ‖Bcol θ b j‖ := by
      field_simp
    rwa [e] at h3

end WTruncation
