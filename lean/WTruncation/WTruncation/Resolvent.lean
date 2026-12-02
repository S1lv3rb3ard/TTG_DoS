import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import WTruncation.Contour

/-!
# Step 5: a function of an operator as a contour integral of its resolvent

`A` is a unital C*-algebra (later: the bounded operators on `ℓ²(Ω*)`), `a` a normal element.

* `res a z` is the resolvent `(z - a)⁻¹`, defined through the continuous functional calculus.
  `res_mul_sub`, `sub_mul_res`: it is the inverse of `z - a` when `z` is not in the spectrum.
  `norm_res_le`: its norm is at most `1 / d` if `z` is at distance at least `d` from the spectrum.
* `cfc_eq_rect`: for an entire function `f` and a rectangle that contains the spectrum,
  `2 π i f(a) = ∮ f(z) (z - a)⁻¹ dz` over the boundary of the rectangle. This is the formula
  `δ_ε(E - A) = (1 / 2πi) ∮_C δ_ε(E - z) R_z(A) dz` of Step 5.
-/

namespace WTruncation

open Complex MeasureTheory Set Function

variable {A : Type*} [CStarAlgebra A]

/-- The resolvent `(z - a)⁻¹`, through the continuous functional calculus. -/
noncomputable def res (a : A) (z : ℂ) : A := cfc (fun t : ℂ ↦ (z - t)⁻¹) a

theorem continuousOn_inv_sub (a : A) {z : ℂ} (hz : ∀ t ∈ spectrum ℂ a, z ≠ t) :
    ContinuousOn (fun t : ℂ ↦ (z - t)⁻¹) (spectrum ℂ a) :=
  ContinuousOn.inv₀ (by fun_prop) (fun t ht ↦ sub_ne_zero.mpr (hz t ht))

theorem cfc_const_sub_id (a : A) [IsStarNormal a] (z : ℂ) :
    cfc (fun t : ℂ ↦ z - t) a = algebraMap ℂ A z - a := by
  rw [cfc_sub (fun _ ↦ z) (fun t ↦ t) a, cfc_const z a, cfc_id' ℂ a]

theorem res_mul_sub (a : A) [IsStarNormal a] {z : ℂ} (hz : ∀ t ∈ spectrum ℂ a, z ≠ t) :
    res a z * (algebraMap ℂ A z - a) = 1 := by
  have hc := continuousOn_inv_sub a hz
  rw [res, ← cfc_const_sub_id a z, ← cfc_mul _ _ a hc, ← cfc_const_one ℂ a]
  exact cfc_congr fun t ht ↦ inv_mul_cancel₀ (sub_ne_zero.mpr (hz t ht))

theorem sub_mul_res (a : A) [IsStarNormal a] {z : ℂ} (hz : ∀ t ∈ spectrum ℂ a, z ≠ t) :
    (algebraMap ℂ A z - a) * res a z = 1 := by
  have hc := continuousOn_inv_sub a hz
  rw [res, ← cfc_const_sub_id a z, ← cfc_mul _ _ a (by fun_prop) hc, ← cfc_const_one ℂ a]
  exact cfc_congr fun t ht ↦ mul_inv_cancel₀ (sub_ne_zero.mpr (hz t ht))

/-- The resolvent has norm at most `1 / d` if `z` is at distance at least `d` from the
spectrum. -/
theorem norm_res_le (a : A) [IsStarNormal a] {z : ℂ} {d : ℝ} (hd : 0 < d)
    (h : ∀ t ∈ spectrum ℂ a, d ≤ ‖z - t‖) : ‖res a z‖ ≤ 1 / d :=
  norm_cfc_le (by positivity) fun t ht ↦ by
    rw [norm_inv, one_div]
    exact inv_anti₀ hd (h t ht)

/-- One side of the contour: the functional calculus commutes with the integral over the
side. -/
theorem cfc_side (a : A) [IsStarNormal a] (w γ : ℝ → ℂ) (hw : Continuous w) (hγ : Continuous γ)
    (hne : ∀ s, ∀ t ∈ spectrum ℂ a, γ s ≠ t) (lo hi : ℝ) (hle : lo ≤ hi) :
    ContinuousOn (fun t ↦ ∫ s in lo..hi, w s * (γ s - t)⁻¹) (spectrum ℂ a) ∧
      cfc (fun t ↦ ∫ s in lo..hi, w s * (γ s - t)⁻¹) a = ∫ s in lo..hi, w s • res a (γ s) := by
  have hcont : ContinuousOn (uncurry fun (s : ℝ) (t : ℂ) ↦ w s * (γ s - t)⁻¹)
      (univ ×ˢ spectrum ℂ a) := by
    refine (hw.comp continuous_fst).continuousOn.mul (ContinuousOn.inv₀ ?_ ?_)
    · exact ((hγ.comp continuous_fst).sub continuous_snd).continuousOn
    · intro p hp
      exact sub_ne_zero.mpr (hne p.1 p.2 hp.2)
  have hK : IsCompact (Icc lo hi ×ˢ spectrum ℂ a) := isCompact_Icc.prod (spectrum.isCompact a)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hcont.mono (prod_mono (subset_univ _) subset_rfl))
  have hCb : ∀ s ∈ Ioc lo hi, ∀ t ∈ spectrum ℂ a, ‖w s * (γ s - t)⁻¹‖ ≤ C :=
    fun s hs t ht ↦ hC (s, t) ⟨Ioc_subset_Icc_self hs, ht⟩
  simp_rw [intervalIntegral.integral_of_le hle]
  constructor
  · refine continuousOn_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
    · intro t ht
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      exact (hcont.comp (Continuous.prodMk_left t).continuousOn
        (fun s _ ↦ ⟨mem_univ s, ht⟩))
    · intro t ht
      exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hCb s hs t ht
    · refine Filter.Eventually.of_forall fun s ↦ ?_
      exact hcont.comp (Continuous.prodMk_right s).continuousOn (fun t ht ↦ ⟨mem_univ s, ht⟩)
  · rw [cfc_setIntegral measurableSet_Ioc (fun (s : ℝ) (t : ℂ) ↦ w s * (γ s - t)⁻¹)
      (fun _ ↦ C) a (hcont.mono (prod_mono (subset_univ _) subset_rfl))
      (ae_restrict_of_forall_mem measurableSet_Ioc hCb) (hasFiniteIntegral_const C)]
    congr 1
    funext s
    exact cfc_const_mul (w s) (fun t ↦ (γ s - t)⁻¹) a (continuousOn_inv_sub a (hne s))

/-- The functional calculus of the combination of the four sides. -/
theorem cfc_combine (a : A) [IsStarNormal a] (F1 F2 F3 F4 : ℂ → ℂ)
    (c1 : ContinuousOn F1 (spectrum ℂ a)) (c2 : ContinuousOn F2 (spectrum ℂ a))
    (c3 : ContinuousOn F3 (spectrum ℂ a)) (c4 : ContinuousOn F4 (spectrum ℂ a)) :
    cfc (fun t ↦ F1 t - F2 t + I • F3 t - I • F4 t) a
      = cfc F1 a - cfc F2 a + I • cfc F3 a - I • cfc F4 a := by
  have cs3 : ContinuousOn (fun t ↦ I • F3 t) (spectrum ℂ a) := c3.const_smul I
  have cs4 : ContinuousOn (fun t ↦ I • F4 t) (spectrum ℂ a) := c4.const_smul I
  have c12 : ContinuousOn (fun t ↦ F1 t - F2 t) (spectrum ℂ a) := c1.sub c2
  have c123 : ContinuousOn (fun t ↦ F1 t - F2 t + I • F3 t) (spectrum ℂ a) := c12.add cs3
  rw [cfc_sub (fun t ↦ F1 t - F2 t + I • F3 t) (fun t ↦ I • F4 t) a c123 cs4,
    cfc_add (a := a) (fun t ↦ F1 t - F2 t) (fun t ↦ I • F3 t) c12 cs3,
    cfc_sub F1 F2 a c1 c2, cfc_smul I F3 a c3, cfc_smul I F4 a c4]

/-- **Step 5.** For an entire function `f` and a rectangle whose interior contains the spectrum
of the normal element `a`, `2 π i f(a)` is the integral of `f(z) (z - a)⁻¹` over the boundary of
the rectangle. -/
theorem cfc_eq_rect (a : A) [IsStarNormal a] (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (x0 x1 y0 y1 : ℝ) (hx : x0 ≤ x1) (hy : y0 ≤ y1)
    (hs : ∀ t ∈ spectrum ℂ a, x0 < t.re ∧ t.re < x1 ∧ y0 < t.im ∧ t.im < y1) :
    (2 * Real.pi * I) • cfc f a
      = (∫ x in x0..x1, f (x + y0 * I) • res a (x + y0 * I))
        - (∫ x in x0..x1, f (x + y1 * I) • res a (x + y1 * I))
        + I • (∫ y in y0..y1, f (x1 + y * I) • res a (x1 + y * I))
        - I • (∫ y in y0..y1, f (x0 + y * I) • res a (x0 + y * I)) := by
  have hne_h : ∀ (y : ℝ), (∀ t ∈ spectrum ℂ a, y ≠ t.im) →
      ∀ s : ℝ, ∀ t ∈ spectrum ℂ a, (s : ℂ) + y * I ≠ t := by
    intro y hy s t ht h
    apply hy t ht
    simpa using congrArg Complex.im h
  have hne_v : ∀ (x : ℝ), (∀ t ∈ spectrum ℂ a, x ≠ t.re) →
      ∀ s : ℝ, ∀ t ∈ spectrum ℂ a, (x : ℂ) + s * I ≠ t := by
    intro x hx s t ht h
    apply hx t ht
    simpa using congrArg Complex.re h
  have hfc := hf.continuous
  obtain ⟨c1, e1⟩ := cfc_side a (fun s : ℝ ↦ f (s + y0 * I)) (fun s : ℝ ↦ (s : ℂ) + y0 * I)
    (by fun_prop) (by fun_prop) (hne_h y0 fun t ht ↦ (hs t ht).2.2.1.ne) x0 x1 hx
  obtain ⟨c2, e2⟩ := cfc_side a (fun s : ℝ ↦ f (s + y1 * I)) (fun s : ℝ ↦ (s : ℂ) + y1 * I)
    (by fun_prop) (by fun_prop) (hne_h y1 fun t ht ↦ (hs t ht).2.2.2.ne') x0 x1 hx
  obtain ⟨c3, e3⟩ := cfc_side a (fun s : ℝ ↦ f (x1 + s * I)) (fun s : ℝ ↦ (x1 : ℂ) + s * I)
    (by fun_prop) (by fun_prop) (hne_v x1 fun t ht ↦ (hs t ht).2.1.ne') y0 y1 hy
  obtain ⟨c4, e4⟩ := cfc_side a (fun s : ℝ ↦ f (x0 + s * I)) (fun s : ℝ ↦ (x0 : ℂ) + s * I)
    (by fun_prop) (by fun_prop) (hne_v x0 fun t ht ↦ (hs t ht).1.ne) y0 y1 hy
  have E := (cfc_combine a _ _ _ _ c1 c2 c3 c4).trans (by rw [e1, e2, e3, e4])
  rw [← E, ← cfc_smul (2 * Real.pi * I) f a hf.continuous.continuousOn]
  refine cfc_congr fun t ht ↦ ?_
  obtain ⟨h1, h2, h3, h4⟩ := hs t ht
  simp only [smul_eq_mul]
  exact (rect_cauchy f hf t x0 x1 y0 y1 h1 h2 h3 h4).symm

end WTruncation
