import WTruncation.ContourBound
import WTruncation.Blocks
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Step 4: compressions, their resolvents, and the gap

A restriction of the operator `H` to a set of labels is realised as the compression `Q H Q` on
the whole space, where `Q` is the orthogonal projection onto the labels (as in (2.61) of the
manuscript, `Ĥ^{(τ,W)} = P_W Ĥ P_W`). The resolvent of the restriction is `(z - Q H Q)⁻¹ Q`.

Algebra (unital C*-algebra `A`):
* `IsCornerInv.unique`: the inverse in a corner is unique.
* `mul_res_comm`: an element that commutes with `a` commutes with the resolvent of `a`.
* `isCornerInv_res`: `(z - b)⁻¹ q` is the inverse of `q (z - a) q` in the corner of `q`, if `b`
  commutes with `q` and `b q = q a q`.

Hilbert space `ℋ`:
* `norm_real_le`: `‖(t - B) ψ‖ ≤ ‖(t + i y - B) ψ‖` for self-adjoint `B`.
* `compression_lower_bound`: if `‖(t - D) ψ‖ ≥ g ‖ψ‖` on the range of `Q`, `D` commutes with `Q`
  and `‖V‖ ≤ h`, then `‖(t - Q (D + V) Q) ψ‖ ≥ (g - h) ‖ψ‖` on the range of `Q`.
* `norm_res_mul_le`: a lower bound `g` for `z - B` on the range of `Q` gives
  `‖(z - B)⁻¹ Q‖ ≤ 1 / g` (Step 4 (ii)).
* `isUnit_of_bounded_below`, `le_of_mem_spectrum`: a self-adjoint operator that is bounded below
  is invertible; a lower bound `g` for `E - B` keeps the spectrum of `B` at distance `g` from `E`.
* `norm_cfc_gaussC_le`: `‖δ_ε(E - B)‖ ≤ (1 / (ε √(2π))) exp(-g² / (2 ε²))` if the spectrum of `B`
  is at distance at least `g` from `E`.
* `norm_compression_gaussC_le`: Step 4 (i) for a compression: a lower bound `g` for `E - B` on the
  range of `Q` gives `‖Q δ_ε(E - B) Q‖ ≤ (1 / (ε √(2π))) exp(-g² / (2 ε²))`.
-/

namespace WTruncation

open Complex

section Algebra

theorem IsCornerInv.unique {A : Type*} [Ring A] {e a r r' : A} (h : IsCornerInv e a r)
    (h' : IsCornerInv e a r') : r = r' := by
  calc r = r * e := h.mul_e.symm
    _ = r * (e * a * e * r') := by rw [h'.mul_inv]
    _ = r * (e * a * e) * r' := by rw [mul_assoc r]
    _ = e * r' := by rw [h.inv_mul]
    _ = r' := h'.e_mul

variable {A : Type*} [CStarAlgebra A]

/-- An element that commutes with `a` commutes with the resolvent of `a`. -/
theorem mul_res_comm {a q : A} [IsStarNormal a] {z : ℂ} (hz : ∀ t ∈ spectrum ℂ a, z ≠ t)
    (hq : q * a = a * q) : q * res a z = res a z * q := by
  have h1 := res_mul_sub a hz
  have h2 := sub_mul_res a hz
  have hc : (algebraMap ℂ A z - a) * q = q * (algebraMap ℂ A z - a) := by
    rw [mul_sub, sub_mul, hq, Algebra.commutes]
  calc q * res a z = res a z * (algebraMap ℂ A z - a) * (q * res a z) := by rw [h1, one_mul]
    _ = res a z * ((algebraMap ℂ A z - a) * q) * res a z := by simp only [mul_assoc]
    _ = res a z * q * ((algebraMap ℂ A z - a) * res a z) := by rw [hc]; simp only [mul_assoc]
    _ = res a z * q := by rw [h2, mul_one]

/-- The resolvent of a compression is the inverse in the corner. -/
theorem isCornerInv_res {q a b : A} [IsStarNormal b] {z : ℂ} (hz : ∀ t ∈ spectrum ℂ b, z ≠ t)
    (hq : q * q = q) (hqb : q * b = b * q) (hb : b * q = q * a * q) :
    IsCornerInv q (algebraMap ℂ A z - a) (res b z * q) := by
  have hc := mul_res_comm hz hqb
  have h1 := res_mul_sub b hz
  have h2 := sub_mul_res b hz
  have e : q * (algebraMap ℂ A z - a) * q = (algebraMap ℂ A z - b) * q := by
    calc q * (algebraMap ℂ A z - a) * q = q * algebraMap ℂ A z * q - q * a * q := by
          rw [mul_sub, sub_mul]
      _ = algebraMap ℂ A z * (q * q) - b * q := by rw [← Algebra.commutes z q, mul_assoc, hb]
      _ = (algebraMap ℂ A z - b) * q := by rw [hq, sub_mul]
  have e' : (algebraMap ℂ A z - b) * q = q * (algebraMap ℂ A z - b) := by
    rw [mul_sub, sub_mul, hqb, Algebra.commutes]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc, hc, mul_assoc, hq]
  · rw [mul_assoc, hq]
  · calc res b z * q * (q * (algebraMap ℂ A z - a) * q)
        = res b z * (q * q) * (algebraMap ℂ A z - b) := by rw [e, e']; simp only [mul_assoc]
      _ = res b z * (algebraMap ℂ A z - b) * q := by rw [hq, mul_assoc, ← e', mul_assoc]
      _ = q := by rw [h1, one_mul]
  · calc q * (algebraMap ℂ A z - a) * q * (res b z * q)
        = (algebraMap ℂ A z - b) * (q * res b z) * q := by rw [e]; simp only [mul_assoc]
      _ = (algebraMap ℂ A z - b) * res b z * (q * q) := by rw [hc]; simp only [mul_assoc]
      _ = q := by rw [h2, one_mul, hq]

/-- The map `X ↦ P X P`. -/
noncomputable def sandwich (P : A) : A →L[ℂ] A :=
  (ContinuousLinearMap.mul ℂ A P).comp ((ContinuousLinearMap.mul ℂ A).flip P)

@[simp] theorem sandwich_apply (P X : A) : sandwich P X = P * (X * P) := rfl

end Algebra

section Hilbert

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

open scoped InnerProductSpace

omit [CompleteSpace ℋ] in
theorem algebraMap_apply' (z : ℂ) (ψ : ℋ) : (algebraMap ℂ (ℋ →L[ℂ] ℋ) z) ψ = z • ψ := by
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

/-- A self-adjoint idempotent does not increase the norm. -/
theorem norm_proj_apply_le {Q : ℋ →L[ℂ] ℋ} (hQ : IsSelfAdjoint Q) (hQQ : Q * Q = Q) (ψ : ℋ) :
    ‖Q ψ‖ ≤ ‖ψ‖ := by
  have h1 : ‖Q‖ ≤ 1 := IsStarProjection.norm_le Q ⟨hQQ, hQ⟩
  calc ‖Q ψ‖ ≤ ‖Q‖ * ‖ψ‖ := Q.le_opNorm ψ
    _ ≤ 1 * ‖ψ‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖ψ‖ := one_mul _

theorem im_inner_self_adjoint {B : ℋ →L[ℂ] ℋ} (hB : IsSelfAdjoint B) (ψ : ℋ) :
    (⟪B ψ, ψ⟫_ℂ).im = 0 := by
  have h : ⟪B ψ, ψ⟫_ℂ = ⟪ψ, B ψ⟫_ℂ := hB.isSymmetric ψ ψ
  have h2 : (starRingEnd ℂ) ⟪ψ, B ψ⟫_ℂ = ⟪B ψ, ψ⟫_ℂ := inner_conj_symm (B ψ) ψ
  rw [← h] at h2
  exact Complex.conj_eq_iff_im.mp h2

/-- For self-adjoint `B`: `‖(t - B) ψ‖ ≤ ‖(t + i y - B) ψ‖`. -/
theorem norm_real_le {B : ℋ →L[ℂ] ℋ} (hB : IsSelfAdjoint B) (t y : ℝ) (ψ : ℋ) :
    ‖(t : ℂ) • ψ - B ψ‖ ≤ ‖((t : ℂ) + y * I) • ψ - B ψ‖ := by
  have e : ((t : ℂ) + y * I) • ψ - B ψ = ((t : ℂ) • ψ - B ψ) + ((y : ℂ) * I) • ψ := by
    rw [add_smul]
    abel
  have him : (⟪(t : ℂ) • ψ - B ψ, ψ⟫_ℂ).im = 0 := by
    rw [inner_sub_left, inner_smul_left, Complex.sub_im, Complex.mul_im, Complex.conj_ofReal,
      Complex.ofReal_re, Complex.ofReal_im, im_inner_self_adjoint hB]
    have h0 : (⟪ψ, ψ⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) ψ
    rw [h0]
    ring
  have hre : RCLike.re ⟪(t : ℂ) • ψ - B ψ, ((y : ℂ) * I) • ψ⟫_ℂ = 0 := by
    rw [inner_smul_right]
    show ((y : ℂ) * I * ⟪(t : ℂ) • ψ - B ψ, ψ⟫_ℂ).re = 0
    generalize ⟪(t : ℂ) • ψ - B ψ, ψ⟫_ℂ = w at him ⊢
    simp [Complex.mul_re, him]
  have hsq := norm_add_sq (𝕜 := ℂ) ((t : ℂ) • ψ - B ψ) (((y : ℂ) * I) • ψ)
  rw [hre, mul_zero, add_zero] at hsq
  rw [e]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hsq]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The gap of a compression: lower bound on the range of `Q`. -/
theorem compression_lower_bound {Q D V : ℋ →L[ℂ] ℋ} (hQ : IsSelfAdjoint Q) (hQQ : Q * Q = Q)
    (hQD : Q * D = D * Q) {h g : ℝ} (hV : ‖V‖ ≤ h) (t : ℝ)
    (hgap : ∀ ψ, Q ψ = ψ → g * ‖ψ‖ ≤ ‖(t : ℂ) • ψ - D ψ‖) (ψ : ℋ) (hψ : Q ψ = ψ) :
    (g - h) * ‖ψ‖ ≤ ‖(t : ℂ) • ψ - (Q * (D + V) * Q) ψ‖ := by
  have e1 : Q (D ψ) = D ψ := by
    have := congrArg (fun T : ℋ →L[ℂ] ℋ ↦ T ψ) hQD
    simp only [mul_apply_eq_comp] at this
    rw [this, hψ]
  have e : (Q * (D + V) * Q) ψ = D ψ + Q (V ψ) := by
    simp only [mul_apply_eq_comp, add_apply, hψ, map_add, e1]
  have hV' : ‖Q (V ψ)‖ ≤ h * ‖ψ‖ :=
    (norm_proj_apply_le hQ hQQ _).trans ((V.le_opNorm ψ).trans
      (mul_le_mul_of_nonneg_right hV (norm_nonneg _)))
  have e2 : (t : ℂ) • ψ - (Q * (D + V) * Q) ψ = ((t : ℂ) • ψ - D ψ) - Q (V ψ) := by
    rw [e]
    abel
  rw [e2]
  have h3 := norm_sub_norm_le ((t : ℂ) • ψ - D ψ) (Q (V ψ))
  have h4 := hgap ψ hψ
  linarith

/-- A point with nonzero imaginary part is not in the spectrum of a self-adjoint operator. -/
theorem ne_of_im_ne_zero {A : Type*} [CStarAlgebra A] {B : A} (hB : IsSelfAdjoint B) {z : ℂ}
    (hz : z.im ≠ 0) : ∀ s ∈ spectrum ℂ B, z ≠ s := fun _ hs e ↦
  hz (e ▸ (spectrum_selfAdjoint hB hs).1)

/-- Step 4 (ii): a lower bound for `z - B` on the range of `Q` bounds `(z - B)⁻¹ Q`. -/
theorem norm_res_mul_le {B Q : ℋ →L[ℂ] ℋ} (hB : IsSelfAdjoint B) (hQ : IsSelfAdjoint Q)
    (hQQ : Q * Q = Q) (hQB : Q * B = B * Q) {z : ℂ} (hz : z.im ≠ 0) {g : ℝ} (hg : 0 < g)
    (hlow : ∀ ψ, Q ψ = ψ → g * ‖ψ‖ ≤ ‖z • ψ - B ψ‖) : ‖res B z * Q‖ ≤ 1 / g := by
  have := hB.isStarNormal
  have hz' := ne_of_im_ne_zero hB hz
  have hc := mul_res_comm hz' hQB
  have h2 := sub_mul_res B hz'
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ ?_
  have e1 : Q ((res B z * Q) φ) = (res B z * Q) φ := by
    have : Q * (res B z * Q) = res B z * Q := by rw [← mul_assoc, hc, mul_assoc, hQQ]
    exact congrArg (fun T : ℋ →L[ℂ] ℋ ↦ T φ) this
  have e2 : z • ((res B z * Q) φ) - B ((res B z * Q) φ) = Q φ := by
    have := congrArg (fun T : ℋ →L[ℂ] ℋ ↦ T (Q φ)) h2
    simp only [mul_apply_eq_comp, sub_apply,
      one_apply_eq_self, algebraMap_apply'] at this
    simpa only [mul_apply_eq_comp] using this
  have h3 := hlow _ e1
  rw [e2] at h3
  have h4 := norm_proj_apply_le hQ hQQ φ
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hg, mul_comm]
  linarith

/-- A self-adjoint operator that is bounded below is invertible. -/
theorem isUnit_of_bounded_below {T : ℋ →L[ℂ] ℋ} (hT : IsSelfAdjoint T) {c : ℝ} (hc : 0 < c)
    (h : ∀ ψ, c * ‖ψ‖ ≤ ‖T ψ‖) : IsUnit T := by
  rw [ContinuousLinearMap.isUnit_iff_bijective,
    ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz]
  refine ⟨?_, ⟨(⟨c⁻¹, (inv_pos.mpr hc).le⟩ : NNReal),
    ContinuousLinearMap.antilipschitz_of_bound T fun ψ ↦ ?_⟩⟩
  · rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro x hx
    have h1 : ⟪T (T x), x⟫_ℂ = 0 := hx (T (T x)) ⟨T x, rfl⟩
    have h2 : ⟪T (T x), x⟫_ℂ = ⟪T x, T x⟫_ℂ := hT.isSymmetric (T x) x
    rw [h2, inner_self_eq_zero] at h1
    have h3 := h x
    rw [h1, norm_zero] at h3
    have h4 : ‖x‖ ≤ 0 := by
      by_contra hne
      have := mul_pos hc (not_le.mp hne)
      linarith
    exact norm_le_zero_iff.mp h4
  · show ‖ψ‖ ≤ c⁻¹ * ‖T ψ‖
    rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact h ψ

/-- A lower bound `g` for `E - B` keeps the spectrum of the self-adjoint `B` at distance `g`
from `E`. -/
theorem le_of_mem_spectrum {B : ℋ →L[ℂ] ℋ} (hB : IsSelfAdjoint B) (E : ℝ) {g : ℝ}
    (hlow : ∀ ψ, g * ‖ψ‖ ≤ ‖(E : ℂ) • ψ - B ψ‖) {s : ℂ} (hs : s ∈ spectrum ℂ B) :
    g ≤ |E - s.re| := by
  by_contra hlt
  rw [not_le] at hlt
  have hsre := hB.mem_spectrum_eq_re hs
  have hsa : IsSelfAdjoint (algebraMap ℂ (ℋ →L[ℂ] ℋ) (s.re : ℂ) - B) :=
    (IsSelfAdjoint.algebraMap _ (Complex.conj_ofReal s.re)).sub hB
  have hu : IsUnit (algebraMap ℂ (ℋ →L[ℂ] ℋ) (s.re : ℂ) - B) := by
    refine isUnit_of_bounded_below hsa (sub_pos.mpr hlt) fun ψ ↦ ?_
    rw [sub_apply, algebraMap_apply']
    have e : (s.re : ℂ) • ψ - B ψ = ((E : ℂ) • ψ - B ψ) - ((E : ℂ) - s.re) • ψ := by
      rw [sub_smul]
      abel
    have h1 := norm_sub_norm_le ((E : ℂ) • ψ - B ψ) (((E : ℂ) - s.re) • ψ)
    have h2 : ‖((E : ℂ) - s.re) • ψ‖ = |E - s.re| * ‖ψ‖ := by
      rw [norm_smul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [e]
    have h3 := hlow ψ
    linarith
  rw [hsre] at hs
  exact (spectrum.mem_iff.mp hs) hu

theorem delta_le_of_le {ε g s : ℝ} (hε : 0 < ε) (hg : 0 ≤ g) (hs : g ≤ |s|) :
    delta ε s ≤ 1 / (ε * √(2 * Real.pi)) * Real.exp (-(g ^ 2) / (2 * ε ^ 2)) := by
  unfold delta
  have hc : 0 ≤ 1 / (ε * √(2 * Real.pi)) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [Real.exp_le_exp]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : g ^ 2 ≤ s ^ 2 := by
    rw [← sq_abs s]
    exact pow_le_pow_left₀ hg hs 2
  linarith

/-- `‖δ_ε(E - B)‖` if the spectrum of `B` is at distance at least `g` from `E`. -/
theorem norm_cfc_gaussC_le {B : ℋ →L[ℂ] ℋ} (hB : IsSelfAdjoint B) {ε g : ℝ} (hε : 0 < ε)
    (hg : 0 ≤ g) (E : ℝ) (h : ∀ s ∈ spectrum ℂ B, g ≤ |E - s.re|) :
    ‖cfc (gaussC ε E) B‖ ≤ 1 / (ε * √(2 * Real.pi)) * Real.exp (-(g ^ 2) / (2 * ε ^ 2)) := by
  have := hB.isStarNormal
  refine norm_cfc_le (by positivity) fun s hs ↦ ?_
  rw [hB.mem_spectrum_eq_re hs, gaussC_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (delta_nonneg hε _)]
  exact delta_le_of_le hε hg (h s hs)

/-- `‖δ_ε(E - B)‖ ≤ 1 / (ε √(2π))` for every self-adjoint `B`. -/
theorem norm_cfc_gaussC_le_const {B : ℋ →L[ℂ] ℋ} (hB : IsSelfAdjoint B) {ε : ℝ} (hε : 0 < ε)
    (E : ℝ) : ‖cfc (gaussC ε E) B‖ ≤ 1 / (ε * √(2 * Real.pi)) := by
  have h := norm_cfc_gaussC_le hB hε le_rfl E fun s _ ↦ abs_nonneg _
  simpa using h

/-- **Step 4 (i)** for a compression `B = Q B Q`: a lower bound `g` for `E - B` on the range of
`Q` gives `‖Q δ_ε(E - B) Q‖ ≤ (1 / (ε √(2π))) exp(-g² / (2 ε²))`. -/
theorem norm_compression_gaussC_le {B Q : ℋ →L[ℂ] ℋ} (hB : IsSelfAdjoint B)
    (hQ : IsSelfAdjoint Q) (hQQ : Q * Q = Q) (hQB : Q * B = B) (hBQ : B * Q = B) {ε g : ℝ}
    (hε : 0 < ε) (hg : 0 < g) (E : ℝ)
    (hlow : ∀ ψ, Q ψ = ψ → g * ‖ψ‖ ≤ ‖(E : ℂ) • ψ - B ψ‖) :
    ‖Q * (cfc (gaussC ε E) B * Q)‖
      ≤ 1 / (ε * √(2 * Real.pi)) * Real.exp (-(g ^ 2) / (2 * ε ^ 2)) := by
  -- the operator `A' = B + (E + g) (1 - Q)`
  set c : ℝ := E + g with hcdef
  set A' : ℋ →L[ℂ] ℋ := B + (c : ℂ) • (1 - Q) with hA'
  have hA'sa : IsSelfAdjoint A' := by
    refine hB.add ?_
    have h1 : IsSelfAdjoint ((1 : ℋ →L[ℂ] ℋ) - Q) := (IsSelfAdjoint.one _).sub hQ
    rw [isSelfAdjoint_iff, star_smul, h1.star_eq]
    congr 1
    exact Complex.conj_ofReal c
  have hQA' : Q * A' = A' * Q := by
    rw [hA', mul_add, add_mul, hQB, hBQ, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
      mul_one, one_mul]
  have hA'Q : A' * Q = Q * B * Q := by
    rw [hA', add_mul, smul_mul_assoc, sub_mul, one_mul, hQQ, sub_self, smul_zero, add_zero, hQB]
  have hBQ' : B * Q = Q * B * Q := by rw [hQB]
  have hQBc : Q * B = B * Q := by rw [hQB, hBQ]
  -- lower bound for `E - A'` on the whole space
  have hlowA : ∀ ψ, g * ‖ψ‖ ≤ ‖(E : ℂ) • ψ - A' ψ‖ := by
    intro ψ
    have hQψ : Q (Q ψ) = Q ψ := congrArg (fun T : ℋ →L[ℂ] ℋ ↦ T ψ) hQQ
    have hBψ : B ψ = B (Q ψ) := (congrArg (fun T : ℋ →L[ℂ] ℋ ↦ T ψ) hBQ).symm
    have hQBψ : Q (B (Q ψ)) = B (Q ψ) := by
      have := congrArg (fun T : ℋ →L[ℂ] ℋ ↦ T (Q ψ)) hQB
      simpa only [mul_apply_eq_comp] using this
    have e : (E : ℂ) • ψ - A' ψ = ((E : ℂ) • Q ψ - B (Q ψ)) + (-(g : ℂ)) • (ψ - Q ψ) := by
      simp only [hA', add_apply, smul_apply,
        sub_apply, one_apply_eq_self, hcdef, ← hBψ]
      push_cast
      module
    have horth : ⟪(E : ℂ) • Q ψ - B (Q ψ), (-(g : ℂ)) • (ψ - Q ψ)⟫_ℂ = 0 := by
      have hu : Q ((E : ℂ) • Q ψ - B (Q ψ)) = (E : ℂ) • Q ψ - B (Q ψ) := by
        rw [map_sub, map_smul, hQψ, hQBψ]
      have hv : Q (ψ - Q ψ) = 0 := by rw [map_sub, hQψ, sub_self]
      rw [inner_smul_right, ← hu]
      have hs : ⟪Q ((E : ℂ) • Q ψ - B (Q ψ)), ψ - Q ψ⟫_ℂ
          = ⟪(E : ℂ) • Q ψ - B (Q ψ), Q (ψ - Q ψ)⟫_ℂ := hQ.isSymmetric _ _
      rw [hs, hv, inner_zero_right, mul_zero]
    have horth2 : ⟪Q ψ, ψ - Q ψ⟫_ℂ = 0 := by
      have hs : ⟪Q (Q ψ), ψ - Q ψ⟫_ℂ = ⟪Q ψ, Q (ψ - Q ψ)⟫_ℂ := hQ.isSymmetric _ _
      rw [hQψ] at hs
      rw [hs, map_sub, hQψ, sub_self, inner_zero_right]
    have p1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    have p2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth2
    rw [add_sub_cancel] at p2
    have l1 := hlow (Q ψ) hQψ
    have l2 : ‖(-(g : ℂ)) • (ψ - Q ψ)‖ = g * ‖ψ - Q ψ‖ := by
      rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hg.le]
    rw [e]
    rw [l2] at p1
    have n1 := norm_nonneg (Q ψ)
    have n2 := norm_nonneg (ψ - Q ψ)
    have n3 := norm_nonneg ((E : ℂ) • Q ψ - B (Q ψ))
    have hsq : (g * ‖Q ψ‖) ^ 2 ≤ ‖(E : ℂ) • Q ψ - B (Q ψ)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) l1 2
    have key : (g * ‖ψ‖) ^ 2 = (g * ‖Q ψ‖) ^ 2 + (g * ‖ψ - Q ψ‖) ^ 2 := by
      have hp : ‖ψ‖ ^ 2 = ‖Q ψ‖ ^ 2 + ‖ψ - Q ψ‖ ^ 2 := by simpa only [sq] using p2
      rw [mul_pow, hp]
      ring
    have key2 : ‖(E : ℂ) • Q ψ - B (Q ψ) + (-(g : ℂ)) • (ψ - Q ψ)‖ ^ 2
        = ‖(E : ℂ) • Q ψ - B (Q ψ)‖ ^ 2 + (g * ‖ψ - Q ψ‖) ^ 2 := by
      simpa only [sq] using p1
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [key, key2]
    linarith
  have hnormA := norm_cfc_gaussC_le hA'sa hε hg.le E
    (fun s hs ↦ le_of_mem_spectrum hA'sa E hlowA hs)
  -- the two resolvents agree in the corner of `Q`
  have := hB.isStarNormal
  have := hA'sa.isStarNormal
  have hres : ∀ z : ℂ, (∀ s ∈ spectrum ℂ B, z ≠ s) → (∀ s ∈ spectrum ℂ A', z ≠ s) →
      sandwich Q (res B z - res A' z) = 0 := by
    intro z h1 h2
    have c1 : IsCornerInv Q (algebraMap ℂ (ℋ →L[ℂ] ℋ) z - B) (res B z * Q) :=
      isCornerInv_res h1 hQQ hQBc hBQ'
    have c2 : IsCornerInv Q (algebraMap ℂ (ℋ →L[ℂ] ℋ) z - B) (res A' z * Q) :=
      isCornerInv_res h2 hQQ hQA' hA'Q
    rw [sandwich_apply, sub_mul, c1.unique c2, sub_self, mul_zero]
  set L : ℝ := max ‖B‖ ‖A'‖ + 1 with hL
  have hLB : ‖B‖ < L := by rw [hL]; linarith [le_max_left ‖B‖ ‖A'‖]
  have hLA : ‖A'‖ < L := by rw [hL]; linarith [le_max_right ‖B‖ ‖A'‖]
  have hvert : ∀ {T : ℋ →L[ℂ] ℋ}, IsSelfAdjoint T → ‖T‖ < L → ∀ t y : ℝ, |t| = L →
      ∀ s ∈ spectrum ℂ T, (t : ℂ) + y * I ≠ s := by
    intro T hT hTL t y ht s hs e
    have h1 := le_norm_sub_of_re hT t y hs
    rw [e, sub_self, norm_zero, ht] at h1
    linarith
  have hhor : ∀ {T : ℋ →L[ℂ] ℋ}, IsSelfAdjoint T → ∀ t y : ℝ, |y| = ε →
      ∀ s ∈ spectrum ℂ T, (t : ℂ) + y * I ≠ s := by
    intro T hT t y hy s hs e
    have h1 := le_norm_sub_of_im hT t y hs
    rw [e, sub_self, norm_zero, hy] at h1
    linarith
  have hcb := contour_bound (sandwich Q) hB hA'sa hε (le_refl (0 : ℝ)) hLB hLA (le_refl (0 : ℝ))
    (E := E) (Gm := 0) (Gv := 0)
    (fun t y hy _ ↦ by rw [hres _ (hhor hB t y hy) (hhor hA'sa t y hy), norm_zero])
    (fun t y hy ↦ by rw [hres _ (hhor hB t y hy) (hhor hA'sa t y hy), norm_zero])
    (fun t y ht _ ↦ by rw [hres _ (hvert hB hLB t y ht) (hvert hA'sa hLA t y ht), norm_zero])
  simp only [zero_mul, add_zero, mul_zero] at hcb
  have hzero : sandwich Q (cfc (gaussC ε E) B - cfc (gaussC ε E) A') = 0 := by
    have hp : 0 < 2 * Real.pi := by positivity
    have : ‖sandwich Q (cfc (gaussC ε E) B - cfc (gaussC ε E) A')‖ ≤ 0 := by
      by_contra hne
      have := mul_pos hp (not_le.mp hne)
      linarith
    exact norm_le_zero_iff.mp this
  have heq : Q * (cfc (gaussC ε E) B * Q) = Q * (cfc (gaussC ε E) A' * Q) := by
    rw [sandwich_apply, sub_mul, mul_sub, sub_eq_zero] at hzero
    exact hzero
  have hQ1 : ‖Q‖ ≤ 1 := IsStarProjection.norm_le Q ⟨hQQ, hQ⟩
  rw [heq]
  calc ‖Q * (cfc (gaussC ε E) A' * Q)‖ ≤ ‖Q‖ * (‖cfc (gaussC ε E) A'‖ * ‖Q‖) :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖cfc (gaussC ε E) A'‖ * 1) :=
        mul_le_mul hQ1 (mul_le_mul_of_nonneg_left hQ1 (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
    _ = ‖cfc (gaussC ε E) A'‖ := by ring
    _ ≤ _ := hnormA

end Hilbert

end WTruncation
