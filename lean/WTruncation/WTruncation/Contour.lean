import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Step 5, scalar part: the Cauchy integral formula on a rectangle

The contour `C` of Step 5 is the boundary of a rectangle. Mathlib has the Cauchy–Goursat theorem
for rectangles (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`) and the Cauchy
integral formula for circles. This file derives the integral formula for a rectangle
`[x0, x1] × [y0, y1]` and an entire function `f`:

`∮ f(z) / (z - t) dz = 2 π i f(t)` for `t` in the open rectangle (`rect_cauchy`).

The integral of `1 / (z - t)` over the four sides is computed with the complex logarithm
(`rect_integral_inv`).
-/

namespace WTruncation

open Complex MeasureTheory intervalIntegral

theorem log_neg_sub_log_of_im_neg {w : ℂ} (hw : w.im < 0) :
    Complex.log (-w) - Complex.log w = Real.pi * I := by
  simp only [Complex.log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hw]
  push_cast
  ring

theorem log_sub_log_neg_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    Complex.log w - Complex.log (-w) = Real.pi * I := by
  simp only [Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hw]
  push_cast
  ring

/-- A horizontal side that does not pass through the height of `t`. -/
theorem integral_inv_horizontal (t : ℂ) (x0 x1 y : ℝ) (hy : y ≠ t.im) :
    ∫ x in x0..x1, ((x : ℂ) + y * I - t)⁻¹
      = Complex.log (x1 + y * I - t) - Complex.log (x0 + y * I - t) := by
  have hne : ∀ x : ℝ, ((x : ℂ) + y * I - t) ∈ slitPlane := fun x ↦ by
    rw [mem_slitPlane_iff]
    right
    simpa using sub_ne_zero.mpr hy
  have hd : ∀ x ∈ Set.uIcc x0 x1, HasDerivAt (fun x : ℝ ↦ Complex.log ((x : ℂ) + y * I - t))
      (((x : ℂ) + y * I - t)⁻¹) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + y * I - t) 1 x := by
      simpa using (((hasDerivAt_id x).ofReal_comp).add_const ((y : ℂ) * I)).sub_const t
    simpa using h1.clog_real (hne x)
  rw [integral_eq_sub_of_hasDerivAt hd]
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x ↦ slitPlane_ne_zero (hne x))

/-- A vertical side to the right of `t`. -/
theorem integral_inv_vertical_right (t : ℂ) (x y0 y1 : ℝ) (hx : t.re < x) :
    I * ∫ y in y0..y1, ((x : ℂ) + y * I - t)⁻¹
      = Complex.log (x + y1 * I - t) - Complex.log (x + y0 * I - t) := by
  have hne : ∀ y : ℝ, ((x : ℂ) + y * I - t) ∈ slitPlane := fun y ↦ by
    rw [mem_slitPlane_iff]
    left
    simpa using hx
  have hd : ∀ y ∈ Set.uIcc y0 y1, HasDerivAt (fun y : ℝ ↦ Complex.log ((x : ℂ) + y * I - t))
      (I * ((x : ℂ) + y * I - t)⁻¹) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ ↦ (x : ℂ) + y * I - t) I y := by
      simpa using ((((hasDerivAt_id y).ofReal_comp).mul_const I).const_add (x : ℂ)).sub_const t
    simpa [div_eq_mul_inv] using h1.clog_real (hne y)
  rw [← intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt hd]
  apply Continuous.intervalIntegrable
  exact continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y ↦ slitPlane_ne_zero (hne y)))

/-- A vertical side to the left of `t`. -/
theorem integral_inv_vertical_left (t : ℂ) (x y0 y1 : ℝ) (hx : x < t.re) :
    I * ∫ y in y0..y1, ((x : ℂ) + y * I - t)⁻¹
      = Complex.log (t - (x + y1 * I)) - Complex.log (t - (x + y0 * I)) := by
  have hne : ∀ y : ℝ, (t - ((x : ℂ) + y * I)) ∈ slitPlane := fun y ↦ by
    rw [mem_slitPlane_iff]
    left
    simpa using hx
  have hd : ∀ y ∈ Set.uIcc y0 y1, HasDerivAt (fun y : ℝ ↦ Complex.log (t - ((x : ℂ) + y * I)))
      (I * ((x : ℂ) + y * I - t)⁻¹) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ ↦ t - ((x : ℂ) + y * I)) (-I) y := by
      simpa using ((((hasDerivAt_id y).ofReal_comp).mul_const I).const_add (x : ℂ)).const_sub t
    have h2 := h1.clog_real (hne y)
    have e : -I / (t - ((x : ℂ) + y * I)) = I * ((x : ℂ) + y * I - t)⁻¹ := by
      rw [← neg_sub t, inv_neg, div_eq_mul_inv]
      ring
    rwa [e] at h2
  rw [← intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt hd]
  apply Continuous.intervalIntegrable
  refine continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y h ↦ ?_))
  exact slitPlane_ne_zero (hne y) (by rw [← neg_sub, h, neg_zero])

/-- The integral of `1 / (z - t)` over the boundary of a rectangle that contains `t`. -/
theorem rect_integral_inv (t : ℂ) (x0 x1 y0 y1 : ℝ) (hx0 : x0 < t.re) (hx1 : t.re < x1)
    (hy0 : y0 < t.im) (hy1 : t.im < y1) :
    (∫ x in x0..x1, ((x : ℂ) + y0 * I - t)⁻¹) - (∫ x in x0..x1, ((x : ℂ) + y1 * I - t)⁻¹)
      + I * (∫ y in y0..y1, ((x1 : ℂ) + y * I - t)⁻¹)
      - I * (∫ y in y0..y1, ((x0 : ℂ) + y * I - t)⁻¹) = 2 * Real.pi * I := by
  rw [integral_inv_horizontal t x0 x1 y0 hy0.ne, integral_inv_horizontal t x0 x1 y1 hy1.ne',
    integral_inv_vertical_right t x1 y0 y1 hx1, integral_inv_vertical_left t x0 y0 y1 hx0]
  have e1 := log_neg_sub_log_of_im_neg (w := (x0 : ℂ) + y0 * I - t) (by simpa using hy0)
  have e2 := log_sub_log_neg_of_im_pos (w := (x0 : ℂ) + y1 * I - t) (by simpa using hy1)
  rw [neg_sub] at e1 e2
  linear_combination e1 + e2

/-- The integral of `dslope f t` over a path that avoids `t`. -/
theorem integral_dslope_side (f : ℂ → ℂ) (hf : Continuous f) (t : ℂ) (γ : ℝ → ℂ)
    (hγ : Continuous γ) (hne : ∀ s, γ s ≠ t) (a b : ℝ) :
    ∫ s in a..b, dslope f t (γ s)
      = (∫ s in a..b, f (γ s) * (γ s - t)⁻¹) - f t * ∫ s in a..b, (γ s - t)⁻¹ := by
  have h : ∀ s, dslope f t (γ s) = f (γ s) * (γ s - t)⁻¹ - f t * (γ s - t)⁻¹ := by
    intro s
    rw [dslope_of_ne _ (hne s), slope_def_field]
    ring
  have hinv : Continuous fun s ↦ (γ s - t)⁻¹ :=
    Continuous.inv₀ (hγ.sub continuous_const) (fun s ↦ sub_ne_zero.mpr (hne s))
  simp_rw [h]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
  · exact ((hf.comp hγ).mul hinv).intervalIntegrable _ _
  · exact (continuous_const.mul hinv).intervalIntegrable _ _

/-- **Cauchy integral formula on a rectangle** for an entire function. -/
theorem rect_cauchy (f : ℂ → ℂ) (hf : Differentiable ℂ f) (t : ℂ) (x0 x1 y0 y1 : ℝ)
    (hx0 : x0 < t.re) (hx1 : t.re < x1) (hy0 : y0 < t.im) (hy1 : t.im < y1) :
    (∫ x in x0..x1, f (x + y0 * I) * ((x : ℂ) + y0 * I - t)⁻¹)
      - (∫ x in x0..x1, f (x + y1 * I) * ((x : ℂ) + y1 * I - t)⁻¹)
      + I * (∫ y in y0..y1, f (x1 + y * I) * ((x1 : ℂ) + y * I - t)⁻¹)
      - I * (∫ y in y0..y1, f (x0 + y * I) * ((x0 : ℂ) + y * I - t)⁻¹)
      = 2 * Real.pi * I * f t := by
  have hg : DifferentiableOn ℂ (dslope f t) Set.univ :=
    (differentiableOn_dslope (by simp)).mpr hf.differentiableOn
  have H := integral_boundary_rect_eq_zero_of_differentiableOn (dslope f t) (⟨x0, y0⟩ : ℂ)
    ⟨x1, y1⟩ (hg.mono (Set.subset_univ _))
  simp only [smul_eq_mul] at H
  have hne_h : ∀ (y : ℝ), y ≠ t.im → ∀ s : ℝ, (s : ℂ) + y * I ≠ t := by
    intro y hy s h
    apply hy
    simpa using congrArg Complex.im h
  have hne_v : ∀ (x : ℝ), x ≠ t.re → ∀ s : ℝ, (x : ℂ) + s * I ≠ t := by
    intro x hx s h
    apply hx
    simpa using congrArg Complex.re h
  rw [integral_dslope_side f hf.continuous t (fun s : ℝ ↦ (s : ℂ) + y0 * I) (by fun_prop)
      (hne_h y0 hy0.ne) x0 x1,
    integral_dslope_side f hf.continuous t (fun s : ℝ ↦ (s : ℂ) + y1 * I) (by fun_prop)
      (hne_h y1 hy1.ne') x0 x1,
    integral_dslope_side f hf.continuous t (fun s : ℝ ↦ (x1 : ℂ) + s * I) (by fun_prop)
      (hne_v x1 hx1.ne') y0 y1,
    integral_dslope_side f hf.continuous t (fun s : ℝ ↦ (x0 : ℂ) + s * I) (by fun_prop)
      (hne_v x0 hx0.ne) y0 y1] at H
  have K := rect_integral_inv t x0 x1 y0 y1 hx0 hx1 hy0 hy1
  linear_combination H + f t * K

end WTruncation
