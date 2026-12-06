import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import DosProofs.AnalyticFamily

/-!
# Analytic functions of a holomorphic family of operators: the contour form

The file `AnalyticFamily` treats `δ_ε` by its Fourier representation. Here a general function
`f`, holomorphic in a disc `|z - c| < R` and continuous on its closure, is treated by the Cauchy
integral over the circle `𝒞 = {|z - c| = R}`, as in the proof of Lemma S2.7:
`f(T) = (2πi)⁻¹ ∮_𝒞 f(z) (z - T)⁻¹ dz`.

* `isUnit_sub_and_norm_inverse_le`: the Neumann series bound. If `x` has the inverse `y`,
  `‖y‖ ≤ r`, `‖d‖ ≤ δ` and `r δ < 1`, then `x - d` is invertible and
  `‖(x - d)⁻¹‖ ≤ r / (1 - r δ)`.
* `resolvent_cfc_normal`: for a normal element `a` and `z` at distance at least `η > 0` from the
  spectrum, `(z - a)⁻¹` is given by the functional calculus and `‖(z - a)⁻¹‖ ≤ 1/η`.
* `cfc_eq_integral_circle`: the Cauchy integral formula for the functional calculus of a normal
  element whose spectrum lies in the closed disc of radius `R - ε` about `c`.
* `contourEntry f c R T u v = (2πi)⁻¹ ∮_𝒞 f(z) ⟨u, (z - T)⁻¹ v⟩ dz`; `contourEntry_eq_cfc`:
  this is `⟨u, f(T) v⟩` for self-adjoint `T` with spectrum in the smaller disc.
* `norm_contourEntry_le`, `differentiableOn_contourEntry`, `contourEntry_conj_unitary`: the
  bound, the holomorphy along a holomorphic family, and the invariance under unitaries that
  fix the line of `u`.
* `StripFamily.stripPeriodic_contourEntry`: **Lemma S2.7 and Corollaries S2.1, S2.2 for general
  `f`, operator form.** The bound of the extension is `2 R M_f / ε`, where `M_f` bounds `|f|`
  on `𝒞` and `ε` is the distance from `𝒞` to the spectra.
-/

namespace DosProofs

open MeasureTheory Complex Set Metric Filter Topology ComplexConjugate

section ring

variable {R : Type*} [NormedRing R] [CompleteSpace R]

omit [CompleteSpace R] in
/-- A right inverse of a unit is its inverse. -/
theorem inverse_eq_of_mul_eq_one {x b : R} (hx : IsUnit x) (h : x * b = 1) :
    Ring.inverse x = b := by
  calc Ring.inverse x = Ring.inverse x * (x * b) := by rw [h, mul_one]
    _ = b := by rw [← mul_assoc, Ring.inverse_mul_cancel x hx, one_mul]

omit [CompleteSpace R] in
/-- The inverse of a conjugate. -/
theorem inverse_conj {x p q : R} (hx : IsUnit x) (hpq : p * q = 1) (hqp : q * p = 1) :
    Ring.inverse (p * x * q) = p * Ring.inverse x * q := by
  have hp : IsUnit p := ⟨⟨p, q, hpq, hqp⟩, rfl⟩
  have hq : IsUnit q := ⟨⟨q, p, hqp, hpq⟩, rfl⟩
  refine inverse_eq_of_mul_eq_one ((hp.mul hx).mul hq) ?_
  calc p * x * q * (p * Ring.inverse x * q)
      = p * (x * (q * p) * Ring.inverse x) * q := by simp only [mul_assoc]
    _ = 1 := by rw [hqp, mul_one, Ring.mul_inverse_cancel x hx, mul_one, hpq]

/-- **Neumann series bound.** -/
theorem isUnit_sub_and_norm_inverse_le {x y d : R} (hxy : x * y = 1) (hyx : y * x = 1) {r δ : ℝ}
    (hy : ‖y‖ ≤ r) (hd : ‖d‖ ≤ δ) (hrδ : r * δ < 1) :
    IsUnit (x - d) ∧ ‖Ring.inverse (x - d)‖ ≤ r / (1 - r * δ) := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hy
  have hyd : ‖y * d‖ ≤ r * δ := (norm_mul_le _ _).trans (mul_le_mul hy hd (norm_nonneg _) hr)
  have hfac : x - d = x * (1 - y * d) := by
    rw [mul_sub, mul_one, ← mul_assoc, hxy, one_mul]
  have hx : IsUnit x := ⟨⟨x, y, hxy, hyx⟩, rfl⟩
  have hu : IsUnit (x - d) := by
    rw [hfac]
    exact hx.mul (Units.oneSub (y * d) (lt_of_le_of_lt hyd hrδ)).isUnit
  refine ⟨hu, ?_⟩
  have hAB : (x - d) * Ring.inverse (x - d) = 1 := Ring.mul_inverse_cancel _ hu
  have hBeq : Ring.inverse (x - d) = y + y * d * Ring.inverse (x - d) := by
    have h1 : y * ((x - d) * Ring.inverse (x - d)) = y := by rw [hAB, mul_one]
    have h2 : y * ((x - d) * Ring.inverse (x - d))
        = Ring.inverse (x - d) - y * d * Ring.inverse (x - d) := by
      rw [← mul_assoc, mul_sub, hyx, sub_mul, one_mul]
    rw [h2] at h1
    exact eq_add_of_sub_eq h1
  have hle : ‖Ring.inverse (x - d)‖ ≤ r + r * δ * ‖Ring.inverse (x - d)‖ := by
    calc ‖Ring.inverse (x - d)‖ = ‖y + y * d * Ring.inverse (x - d)‖ := congrArg norm hBeq
      _ ≤ ‖y‖ + ‖y * d * Ring.inverse (x - d)‖ := norm_add_le _ _
      _ ≤ ‖y‖ + ‖y * d‖ * ‖Ring.inverse (x - d)‖ := add_le_add le_rfl (norm_mul_le _ _)
      _ ≤ r + r * δ * ‖Ring.inverse (x - d)‖ :=
          add_le_add hy (mul_le_mul_of_nonneg_right hyd (norm_nonneg _))
  rw [le_div_iff₀ (by linarith)]
  have : ‖Ring.inverse (x - d)‖ * (1 - r * δ)
      = ‖Ring.inverse (x - d)‖ - r * δ * ‖Ring.inverse (x - d)‖ := by ring
  linarith

end ring

/-- A point of the circle of radius `R` about `c` is at distance at least `ε` from the closed
disc of radius `R - ε`. -/
theorem le_norm_circleMap_sub {c : ℂ} {R ε : ℝ} (hR : 0 ≤ R) (θ : ℝ) {w : ℂ}
    (hw : w ∈ closedBall c (R - ε)) : ε ≤ ‖circleMap c R θ - w‖ := by
  have h1 : ‖circleMap c R θ - c‖ = R := by
    rw [circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg hR]
  have h2 : ‖w - c‖ ≤ R - ε := by rwa [mem_closedBall, dist_eq_norm] at hw
  have h3 := norm_sub_norm_le (circleMap c R θ - c) (w - c)
  rw [sub_sub_sub_cancel_right] at h3
  linarith

/-- The weight `(2πi)⁻¹ z'(θ) f(z(θ))` of the Cauchy integral over the circle
`z(θ) = c + R e^{iθ}`. -/
noncomputable def circleWeight (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (θ : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * I)⁻¹ * (circleMap 0 R θ * I * f (circleMap c R θ))

theorem continuous_circleWeight {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hfs : ContinuousOn f (sphere c R)) : Continuous (circleWeight f c R) :=
  continuous_const.mul (((continuous_circleMap 0 R).mul continuous_const).mul
    (hfs.comp_continuous (continuous_circleMap c R) fun θ ↦ circleMap_mem_sphere c hR.le θ))

theorem norm_circleWeight_le {f : ℂ → ℂ} {c : ℂ} {R Mf : ℝ} (hR : 0 ≤ R) {θ : ℝ}
    (h : ‖f (circleMap c R θ)‖ ≤ Mf) : ‖circleWeight f c R θ‖ ≤ (2 * Real.pi)⁻¹ * (R * Mf) := by
  have h2pi : ‖(2 * (Real.pi : ℂ) * I)‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  unfold circleWeight
  rw [norm_mul, norm_mul, norm_mul, norm_inv, h2pi, norm_circleMap_zero, norm_I, mul_one,
    abs_of_nonneg hR]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hR) (by positivity)

/-- The Cauchy integral formula with the weight `circleWeight`. -/
theorem integral_circleWeight {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hf : DiffContOnCl ℂ f (ball c R))
    {w : ℂ} (hw : w ∈ ball c R) :
    ∫ θ in Ioc 0 (2 * Real.pi), circleWeight f c R θ * (circleMap c R θ - w)⁻¹ = f w := by
  have h := hf.circleIntegral_sub_inv_smul hw
  rw [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le] at h
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero]
  have e : ∫ θ in Ioc 0 (2 * Real.pi), circleWeight f c R θ * (circleMap c R θ - w)⁻¹
      = (2 * (Real.pi : ℂ) * I)⁻¹ * ∫ θ in Ioc 0 (2 * Real.pi),
        deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ • f (circleMap c R θ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    simp only [circleWeight, deriv_circleMap, smul_eq_mul]
    ring
  rw [e, h, smul_eq_mul, inv_mul_cancel_left₀ hpi]

section cstar

variable {A : Type*} [CStarAlgebra A]

/-- The resolvent of a normal element at a point at distance at least `η` from the spectrum. -/
theorem resolvent_cfc_normal {a : A} (ha : IsStarNormal a) {z : ℂ} {η : ℝ} (hη : 0 < η)
    (hz : ∀ w ∈ spectrum ℂ a, η ≤ ‖z - w‖) :
    cfc (fun w : ℂ ↦ (z - w)⁻¹) a * (algebraMap ℂ A z - a) = 1
      ∧ (algebraMap ℂ A z - a) * cfc (fun w : ℂ ↦ (z - w)⁻¹) a = 1
      ∧ ‖cfc (fun w : ℂ ↦ (z - w)⁻¹) a‖ ≤ 1 / η := by
  have hne : ∀ w ∈ spectrum ℂ a, z - w ≠ 0 := by
    intro w hw h0
    have := hz w hw
    rw [h0, norm_zero] at this
    linarith
  have hf : ContinuousOn (fun w : ℂ ↦ (z - w)⁻¹) (spectrum ℂ a) :=
    (continuousOn_const.sub continuousOn_id).inv₀ hne
  have hg : ContinuousOn (fun w : ℂ ↦ z - w) (spectrum ℂ a) :=
    continuousOn_const.sub continuousOn_id
  have hzT : algebraMap ℂ A z - a = cfc (fun w : ℂ ↦ z - w) a := by
    rw [cfc_sub (fun _ ↦ z) (fun w ↦ w) a, cfc_const z a, cfc_id' ℂ a]
  have hone : cfc (fun w : ℂ ↦ (z - w)⁻¹ * (z - w)) a = 1 := by
    rw [← cfc_const_one ℂ a]
    exact cfc_congr fun w hw ↦ inv_mul_cancel₀ (hne w hw)
  have hone' : cfc (fun w : ℂ ↦ (z - w) * (z - w)⁻¹) a = 1 := by
    rw [← cfc_const_one ℂ a]
    exact cfc_congr fun w hw ↦ mul_inv_cancel₀ (hne w hw)
  refine ⟨?_, ?_, ?_⟩
  · rw [hzT, ← cfc_mul (fun w ↦ (z - w)⁻¹) (fun w ↦ z - w) a hf hg]; exact hone
  · rw [hzT, ← cfc_mul (fun w ↦ z - w) (fun w ↦ (z - w)⁻¹) a hg hf]; exact hone'
  · refine norm_cfc_le (by positivity) fun w hw ↦ ?_
    rw [norm_inv, one_div]
    exact inv_anti₀ hη (hz w hw)

/-- The resolvent on the circle, for a normal element with spectrum in the smaller disc plus a
perturbation of norm `δ < ε`. -/
theorem isUnit_circle_sub {a d : A} (ha : IsStarNormal a) {c : ℂ} {R ε δ : ℝ} (hR : 0 ≤ R)
    (hε : 0 < ε) (hspec : spectrum ℂ a ⊆ closedBall c (R - ε)) (hd : ‖d‖ ≤ δ) (hδ : δ < ε)
    (θ : ℝ) :
    IsUnit (algebraMap ℂ A (circleMap c R θ) - (a + d))
      ∧ ‖Ring.inverse (algebraMap ℂ A (circleMap c R θ) - (a + d))‖ ≤ 1 / (ε - δ) := by
  obtain ⟨hl, hr, hn⟩ := resolvent_cfc_normal ha hε fun w hw ↦
    le_norm_circleMap_sub hR θ (hspec hw)
  have hrδ : 1 / ε * δ < 1 := by rw [one_div, inv_mul_lt_iff₀ hε]; linarith
  have key := isUnit_sub_and_norm_inverse_le hr hl hn hd hrδ
  have e1 : algebraMap ℂ A (circleMap c R θ) - (a + d)
      = algebraMap ℂ A (circleMap c R θ) - a - d := by abel
  have hne : ε - δ ≠ 0 := by linarith
  have e2 : 1 / ε / (1 - 1 / ε * δ) = 1 / (ε - δ) := by
    have : 1 - 1 / ε * δ = (ε - δ) / ε := by field_simp
    rw [this]
    field_simp
  rw [e1, ← e2]
  exact key

theorem continuous_inverse_circle {a : A} {c : ℂ} {R : ℝ}
    (hu : ∀ θ, IsUnit (algebraMap ℂ A (circleMap c R θ) - a)) :
    Continuous fun θ : ℝ ↦ Ring.inverse (algebraMap ℂ A (circleMap c R θ) - a) := by
  refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
  obtain ⟨x, hx⟩ := hu θ
  have h1 : ContinuousAt Ring.inverse (algebraMap ℂ A (circleMap c R θ) - a) := by
    rw [← hx]; exact NormedRing.inverse_continuousAt x
  have h2 : Continuous fun θ : ℝ ↦ algebraMap ℂ A (circleMap c R θ) - a :=
    ((continuous_algebraMap ℂ A).comp (continuous_circleMap c R)).sub continuous_const
  exact ContinuousAt.comp (g := Ring.inverse) h1 h2.continuousAt

/-- **Cauchy integral formula for the functional calculus.** -/
theorem cfc_eq_integral_circle {a : A} (ha : IsStarNormal a) {c : ℂ} {R ε : ℝ} (hR : 0 < R)
    (hε : 0 < ε) (hspec : spectrum ℂ a ⊆ closedBall c (R - ε)) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball c R)) :
    cfc f a = ∫ θ in Ioc 0 (2 * Real.pi),
      circleWeight f c R θ • Ring.inverse (algebraMap ℂ A (circleMap c R θ) - a) := by
  have hfs : ContinuousOn f (sphere c R) := hf.continuousOn.mono (by
    rw [closure_ball c hR.ne']; exact sphere_subset_closedBall)
  have hK := continuous_circleWeight hR hfs
  have hdist : ∀ θ, ∀ w ∈ spectrum ℂ a, ε ≤ ‖circleMap c R θ - w‖ := fun θ w hw ↦
    le_norm_circleMap_sub hR.le θ (hspec hw)
  have hne : ∀ θ, ∀ w ∈ spectrum ℂ a, circleMap c R θ - w ≠ 0 := by
    intro θ w hw h0
    have := hdist θ w hw
    rw [h0, norm_zero] at this
    linarith
  have hball : ∀ w ∈ spectrum ℂ a, w ∈ ball c R := fun w hw ↦ by
    have := hspec hw
    rw [mem_closedBall] at this
    rw [mem_ball]
    linarith
  have h1 : cfc f a = cfc (fun w ↦ ∫ θ in Ioc 0 (2 * Real.pi),
      circleWeight f c R θ * (circleMap c R θ - w)⁻¹) a :=
    cfc_congr fun w hw ↦ (integral_circleWeight hf (hball w hw)).symm
  have hcont : ContinuousOn (Function.uncurry fun (θ : ℝ) (w : ℂ) ↦
      circleWeight f c R θ * (circleMap c R θ - w)⁻¹) (Ioc 0 (2 * Real.pi) ×ˢ spectrum ℂ a) := by
    have : ContinuousOn (fun p : ℝ × ℂ ↦ circleWeight f c R p.1 * (circleMap c R p.1 - p.2)⁻¹)
        (Ioc 0 (2 * Real.pi) ×ˢ spectrum ℂ a) := by
      refine ContinuousOn.mul (hK.comp continuous_fst).continuousOn (ContinuousOn.inv₀ ?_ ?_)
      · exact (((continuous_circleMap c R).comp continuous_fst).sub continuous_snd).continuousOn
      · rintro ⟨θ, w⟩ ⟨_, hw⟩
        exact hne θ w hw
    exact this
  have hbound : ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * Real.pi))), ∀ w ∈ spectrum ℂ a,
      ‖circleWeight f c R θ * (circleMap c R θ - w)⁻¹‖ ≤ ‖circleWeight f c R θ‖ * ε⁻¹ := by
    refine ae_of_all _ fun θ w hw ↦ ?_
    rw [norm_mul, norm_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hε (hdist θ w hw)) (norm_nonneg _)
  have hint : HasFiniteIntegral (fun θ ↦ ‖circleWeight f c R θ‖ * ε⁻¹)
      (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    ((hK.norm.mul continuous_const).integrableOn_Ioc).hasFiniteIntegral
  have h2 := cfc_setIntegral (μ := volume) measurableSet_Ioc
    (fun (θ : ℝ) (w : ℂ) ↦ circleWeight f c R θ * (circleMap c R θ - w)⁻¹)
    (fun θ ↦ ‖circleWeight f c R θ‖ * ε⁻¹) a hcont hbound hint ha
  rw [h1, h2]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  obtain ⟨hl, hr, -⟩ := resolvent_cfc_normal ha hε (hdist θ)
  have hu : IsUnit (algebraMap ℂ A (circleMap c R θ) - a) := ⟨⟨_, _, hr, hl⟩, rfl⟩
  have hc : ContinuousOn (fun w : ℂ ↦ (circleMap c R θ - w)⁻¹) (spectrum ℂ a) :=
    (continuousOn_const.sub continuousOn_id).inv₀ (hne θ)
  rw [inverse_eq_of_mul_eq_one hu hr]
  exact cfc_const_mul (circleWeight f c R θ) (fun w : ℂ ↦ (circleMap c R θ - w)⁻¹) a hc

end cstar

section contourEntry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `(2πi)⁻¹ ∮ f(z) ⟨u, (z - T)⁻¹ v⟩ dz` over the circle of radius `R` about `c`. For
self-adjoint `T` with spectrum inside the circle this is `⟨u, f(T) v⟩` (`contourEntry_eq_cfc`);
the integral is also defined when `T` is not self-adjoint. -/
noncomputable def contourEntry (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (T : H →L[ℂ] H) (u v : H) : ℂ :=
  ∫ θ in Ioc 0 (2 * Real.pi), circleWeight f c R θ
    * inner ℂ u (Ring.inverse (algebraMap ℂ (H →L[ℂ] H) (circleMap c R θ) - T) v)

theorem continuous_contourEntry_integrand {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hfs : ContinuousOn f (sphere c R)) {T : H →L[ℂ] H}
    (hu : ∀ θ, IsUnit (algebraMap ℂ (H →L[ℂ] H) (circleMap c R θ) - T)) (u v : H) :
    Continuous fun θ : ℝ ↦ circleWeight f c R θ
      * inner ℂ u (Ring.inverse (algebraMap ℂ (H →L[ℂ] H) (circleMap c R θ) - T) v) :=
  (continuous_circleWeight hR hfs).mul
    ((entryCLM u v).continuous.comp (continuous_inverse_circle hu))

/-- For self-adjoint `T` with spectrum in the closed disc of radius `R - ε`,
`contourEntry f c R T u v = ⟨u, f(T) v⟩`. -/
theorem contourEntry_eq_cfc {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {c : ℂ} {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hspec : spectrum ℂ T ⊆ closedBall c (R - ε)) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball c R)) (u v : H) :
    contourEntry f c R T u v = inner ℂ u (cfc f T v) := by
  have hfs : ContinuousOn f (sphere c R) := hf.continuousOn.mono (by
    rw [closure_ball c hR.ne']; exact sphere_subset_closedBall)
  have hu : ∀ θ, IsUnit (algebraMap ℂ (H →L[ℂ] H) (circleMap c R θ) - T) := fun θ ↦ by
    obtain ⟨hl, hr, -⟩ := resolvent_cfc_normal hT.isStarNormal hε fun w hw ↦
      le_norm_circleMap_sub hR.le θ (hspec hw)
    exact ⟨⟨_, _, hr, hl⟩, rfl⟩
  have hint : Integrable (fun θ : ℝ ↦ circleWeight f c R θ
      • Ring.inverse (algebraMap ℂ (H →L[ℂ] H) (circleMap c R θ) - T))
      (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    ((continuous_circleWeight hR hfs).smul (continuous_inverse_circle hu)).integrableOn_Ioc
  rw [cfc_eq_integral_circle hT.isStarNormal hR hε hspec hf, ← entryCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm _ hint]
  unfold contourEntry
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  simp only [entryCLM_apply, smul_apply, inner_smul_right]

omit [CompleteSpace H] in
theorem norm_inner_inverse_le {B : H →L[ℂ] H} {r : ℝ} (hB : ‖B‖ ≤ r) (u v : H) :
    ‖inner ℂ u (B v)‖ ≤ ‖u‖ * (r * ‖v‖) :=
  (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((B.le_opNorm v).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))) (norm_nonneg _))

omit [CompleteSpace H] in
/-- The bound of the contour integral: `R M_f r ‖u‖ ‖v‖`, if `|f| ≤ M_f` on the circle and the
resolvents on the circle have norm at most `r`. -/
theorem norm_contourEntry_le {T : H →L[ℂ] H} {f : ℂ → ℂ} {c : ℂ} {R Mf r : ℝ} (hR : 0 < R)
    (hMf : ∀ θ, ‖f (circleMap c R θ)‖ ≤ Mf)
    (hinv : ∀ θ, ‖Ring.inverse (algebraMap ℂ (H →L[ℂ] H) (circleMap c R θ) - T)‖ ≤ r)
    (u v : H) : ‖contourEntry f c R T u v‖ ≤ R * Mf * r * ‖u‖ * ‖v‖ := by
  have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf 0)
  have hpt : ∀ θ ∈ Ioc 0 (2 * Real.pi), ‖circleWeight f c R θ
      * inner ℂ u (Ring.inverse (algebraMap ℂ (H →L[ℂ] H) (circleMap c R θ) - T) v)‖
        ≤ (2 * Real.pi)⁻¹ * (R * Mf) * (‖u‖ * (r * ‖v‖)) := fun θ _ ↦ by
    rw [norm_mul]
    exact mul_le_mul (norm_circleWeight_le hR.le (hMf θ)) (norm_inner_inverse_le (hinv θ) u v)
      (norm_nonneg _) (by positivity)
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (measure_Ioc_lt_top (a := (0 : ℝ)) (b := 2 * Real.pi)) hpt
  rw [Real.volume_real_Ioc_of_le Real.two_pi_pos.le, sub_zero] at h
  unfold contourEntry
  refine h.trans (le_of_eq ?_)
  have := Real.pi_pos
  field_simp

/-- **Analyticity of the contour integral along a holomorphic family.** -/
theorem differentiableOn_contourEntry {T : ℂ → H →L[ℂ] H} {U : Set ℂ} (hU : IsOpen U)
    (hT : DifferentiableOn ℂ T U) {f : ℂ → ℂ} {c : ℂ} {R r : ℝ} (hR : 0 < R)
    (hfs : ContinuousOn f (sphere c R))
    (hunit : ∀ w ∈ U, ∀ θ, IsUnit (algebraMap ℂ (H →L[ℂ] H) (circleMap c R θ) - T w)
      ∧ ‖Ring.inverse (algebraMap ℂ (H →L[ℂ] H) (circleMap c R θ) - T w)‖ ≤ r) (u v : H) :
    DifferentiableOn ℂ (fun w ↦ contourEntry f c R (T w) u v) U := by
  unfold contourEntry
  refine differentiableOn_integral_of_dominated hU
    (bound := fun θ ↦ ‖circleWeight f c R θ‖ * (‖u‖ * (r * ‖v‖)))
    (fun w hw ↦ (continuous_contourEntry_integrand hR hfs
      (fun θ ↦ (hunit w hw θ).1) u v).aestronglyMeasurable)
    (fun w hw θ ↦ ?_)
    (((continuous_circleWeight hR hfs).norm.mul continuous_const).integrableOn_Ioc)
    (fun θ ↦ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_inner_inverse_le (hunit w hw θ).2 u v) (norm_nonneg _)
  · intro w hw
    have h1 : DifferentiableWithinAt ℂ
        (fun w ↦ algebraMap ℂ (H →L[ℂ] H) (circleMap c R θ) - T w) U w :=
      (hT w hw).const_sub _
    have h2 := (differentiableAt_inverse (𝕜 := ℂ) (hunit w hw θ).1).comp_differentiableWithinAt
      w h1
    have h3 := (entryCLM u v).differentiableAt.comp_differentiableWithinAt w h2
    exact h3.const_mul _

/-- Conjugation by a unitary that maps `u` to a multiple of `u` does not change
`contourEntry f c R T u u`. -/
theorem contourEntry_conj_unitary {V : H →L[ℂ] H} (hV : V ∈ unitary (H →L[ℂ] H)) {u : H}
    {c' : ℂ} (hc : ‖c'‖ = 1) (hVu : V u = c' • u) (f : ℂ → ℂ) (c : ℂ) (R : ℝ) {T : H →L[ℂ] H}
    (hu : ∀ θ, IsUnit (algebraMap ℂ (H →L[ℂ] H) (circleMap c R θ) - T)) :
    contourEntry f c R (star V * T * V) u u = contourEntry f c R T u u := by
  unfold contourEntry
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  beta_reduce
  congr 1
  obtain ⟨h1, h2⟩ := Unitary.mem_iff.mp hV
  have hA : algebraMap ℂ (H →L[ℂ] H) (circleMap c R θ) - star V * T * V
      = star V * (algebraMap ℂ (H →L[ℂ] H) (circleMap c R θ) - T) * V := by
    rw [mul_sub, sub_mul, ← Algebra.commutes (circleMap c R θ) (star V), mul_assoc _ (star V) V,
      h1, mul_one]
  have hcc : conj c' * c' = 1 := by rw [Complex.conj_mul', hc]; simp
  rw [hA, inverse_conj (hu θ) h1 h2, mul_apply_eq_comp, mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hVu, map_smul,
    inner_smul_left, inner_smul_right, ← mul_assoc, hcc, one_mul]

/-- **Lemma S2.7 and Corollaries S2.1, S2.2 for general `f`, operator form.** Let `T` be
holomorphic and bounded by `C` in the strip `|Im w| < ρ` and self-adjoint on the real axis with
spectra in the closed disc of radius `R - ε` about `c`, let `T (w + 1)` be unitarily equivalent
to `T w` by a unitary that maps the unit vector `u` to a multiple of `u`, let `f` be continuous
on the circle `𝒞` of radius `R` about `c` with `|f| ≤ M_f` there, and let `0 < ρ_g < ρ/2` with
`(2C/ρ) ρ_g ≤ ε/2`. Then `w ↦ contourEntry f c R (T w) u u`, which is `⟨u, f(T x) u⟩` for real
`x` if `f` is holomorphic inside `𝒞`, is `1`-periodic, continuous in the closed strip
`|Im w| ≤ ρ_g`, holomorphic in its interior and bounded there by `2 R M_f / ε`. -/
theorem StripFamily.stripPeriodic_contourEntry {T : ℂ → H →L[ℂ] H} {ρ C : ℝ}
    (hT : StripFamily T ρ C) (hρ : 0 < ρ) {c : ℂ} {R ε Mf : ℝ} (hR : 0 < R) (hε : 0 < ε)
    {f : ℂ → ℂ} (hfs : ContinuousOn f (sphere c R)) (hMf : ∀ z ∈ sphere c R, ‖f z‖ ≤ Mf)
    (hspec : ∀ x : ℝ, spectrum ℂ (T x) ⊆ closedBall c (R - ε)) {ρg : ℝ} (hρg : ρg < ρ / 2)
    (hρε : 2 * C / ρ * ρg ≤ ε / 2) {u : H} (hu : ‖u‖ = 1)
    (hper : ∀ w : ℂ, |w.im| < ρ → ∃ V : H →L[ℂ] H, V ∈ unitary (H →L[ℂ] H)
      ∧ (∃ c' : ℂ, ‖c'‖ = 1 ∧ V u = c' • u) ∧ star V * T w * V = T (w + 1)) :
    StripPeriodic (fun w ↦ contourEntry f c R (T w) u u) ρg (2 * R * Mf / ε) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hT.bound 0 (by simpa using hρ))
  have hC' : 0 ≤ 2 * C / ρ := by positivity
  -- the resolvents on the circle for `T w`, `|Im w| < ρ/2`, `(2C/ρ)|Im w| ≤ δ < ε`
  have hres : ∀ w : ℂ, |w.im| < ρ / 2 → ∀ δ : ℝ, 2 * C / ρ * |w.im| ≤ δ → δ < ε → ∀ θ,
      IsUnit (algebraMap ℂ (H →L[ℂ] H) (circleMap c R θ) - T w)
      ∧ ‖Ring.inverse (algebraMap ℂ (H →L[ℂ] H) (circleMap c R θ) - T w)‖ ≤ 1 / (ε - δ) := by
    intro w hw δ hδ hδε θ
    have key := isUnit_circle_sub (hT.sa w.re).isStarNormal hR.le hε (hspec w.re)
      ((hT.norm_sub_re_le hρ hw).trans hδ) hδε θ
    rwa [show T w.re + (T w - T w.re) = T w by abel] at key
  obtain ⟨U, hUdef⟩ : ∃ U : Set ℂ,
      U = {w : ℂ | |w.im| < ρ / 2} ∩ {w : ℂ | 2 * C / ρ * |w.im| < 3 / 4 * ε} := ⟨_, rfl⟩
  have hUo : IsOpen U := by
    rw [hUdef]
    exact (isOpen_strip _).inter (isOpen_lt
      (continuous_const.mul (continuous_abs.comp Complex.continuous_im)) continuous_const)
  have hsubT : U ⊆ {w : ℂ | |w.im| < ρ} := fun w hw ↦ by
    rw [hUdef] at hw
    have := hw.1
    simp only [Set.mem_ofPred_eq] at this ⊢
    linarith
  have hdiff : DifferentiableOn ℂ (fun w ↦ contourEntry f c R (T w) u u) U := by
    refine differentiableOn_contourEntry (r := 1 / (ε - 3 / 4 * ε)) hUo (hT.diff.mono hsubT) hR
      hfs (fun w hw θ ↦ ?_) u u
    rw [hUdef] at hw
    exact hres w hw.1 (3 / 4 * ε) (le_of_lt hw.2) (by linarith) θ
  have hsub : {w : ℂ | |w.im| ≤ ρg} ⊆ U := fun w hw ↦ by
    simp only [Set.mem_ofPred_eq] at hw
    rw [hUdef]
    refine ⟨show |w.im| < ρ / 2 by linarith, show 2 * C / ρ * |w.im| < 3 / 4 * ε from ?_⟩
    have := mul_le_mul_of_nonneg_left hw hC'
    linarith
  refine ⟨hdiff.continuousOn.mono hsub, hdiff.mono fun w hw ↦ hsub ?_, fun w hw ↦ ?_,
    fun w hw ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq] at hw ⊢; exact le_of_lt hw
  · obtain ⟨V, hV, ⟨c', hc, hVu⟩, hconj⟩ := hper w (by linarith)
    have hwU : w ∈ U := hsub hw
    rw [hUdef] at hwU
    rw [← hconj]
    exact contourEntry_conj_unitary hV hc hVu f c R fun θ ↦
      (hres w hwU.1 (3 / 4 * ε) (le_of_lt hwU.2) (by linarith) θ).1
  · have hδ : 2 * C / ρ * |w.im| ≤ ε / 2 := (mul_le_mul_of_nonneg_left hw hC').trans hρε
    have h := norm_contourEntry_le (f := f) (c := c) (Mf := Mf) hR
      (fun θ ↦ hMf _ (circleMap_mem_sphere c hR.le θ))
      (fun θ ↦ (hres w (by linarith) (ε / 2) hδ (by linarith) θ).2) u u
    rw [hu, mul_one, mul_one] at h
    refine h.trans (le_of_eq ?_)
    field_simp
    ring

end contourEntry

end DosProofs
