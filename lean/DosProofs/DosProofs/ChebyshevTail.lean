import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import DosProofs.GaussianEllipse
import DosProofs.ChebyshevBound
import DosProofs.GaussPert

/-!
# The tail of the Chebyshev series of the Gaussian (Proposition S2.1 and Lemma 2.6)

* `ellipseWeight`: `θ ↦ e^{-(cos θ cosh y - sE)²/(2 s² ε²)}`.
* `integral_ellipseWeight_le`: the bound of `∫_0^π` of this function (split at
  `|cos θ| = (1 + |sE|)/2` and substitution `w = cos θ cosh y`).
* `chebCoeff`: the Chebyshev coefficients (chebcoeff) of `x ↦ δ_ε(E - x/s)`.
* `integral_chebIntegrand_shift`: the contour shift `θ ↦ θ - iy` (Cauchy's theorem on a rectangle
  and periodicity).
* `abs_chebCoeff_le`: the bound of one coefficient, for every real `y`.
* `chebCoeff_tail_le`: **Proposition S2.1**, the bound (tailbound) with `y = P s² ε²`.
* `chebCoeff_tail_le_gaussian`: **Lemma 2.6, second inequality**,
  `∑_{n ≥ P} |c_n(E)| ≤ 20/(π P s ε²) e^{-P²s²ε²/2}`.
-/

namespace DosProofs

open MeasureTheory intervalIntegral Set

/-- `θ ↦ e^{-(cos θ cosh y - sE)²/(2 s² ε²)}`. -/
noncomputable def ellipseWeight (ε s E y θ : ℝ) : ℝ :=
  Real.exp (-(Real.cos θ * Real.cosh y - s * E) ^ 2 / (2 * s ^ 2 * ε ^ 2))

theorem continuous_ellipseWeight (ε s E y : ℝ) : Continuous (ellipseWeight ε s E y) := by
  unfold ellipseWeight
  fun_prop

theorem ellipseWeight_pos (ε s E y θ : ℝ) : 0 < ellipseWeight ε s E y θ := Real.exp_pos _

theorem integrable_gauss_shift {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) (c : ℝ) :
    Integrable fun u : ℝ ↦ Real.exp (-(u - c) ^ 2 / (2 * s ^ 2 * ε ^ 2)) := by
  have hb : 0 < 1 / (2 * s ^ 2 * ε ^ 2) := by positivity
  have h := (integrable_exp_neg_mul_sq hb).comp_sub_right c
  refine h.congr (ae_of_all _ fun u ↦ ?_)
  simp only []
  congr 1
  field_simp

theorem integral_gauss_shift {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) (c : ℝ) :
    ∫ u : ℝ, Real.exp (-(u - c) ^ 2 / (2 * s ^ 2 * ε ^ 2)) = √(2 * Real.pi) * (s * ε) := by
  have hb : 0 < 1 / (2 * s ^ 2 * ε ^ 2) := by positivity
  have h1 : ∀ u : ℝ, Real.exp (-(u - c) ^ 2 / (2 * s ^ 2 * ε ^ 2))
      = (fun v : ℝ ↦ Real.exp (-(1 / (2 * s ^ 2 * ε ^ 2)) * v ^ 2)) (u - c) := by
    intro u
    simp only []
    congr 1
    field_simp
  simp_rw [h1]
  rw [integral_sub_right_eq_self (fun v : ℝ ↦ Real.exp (-(1 / (2 * s ^ 2 * ε ^ 2)) * v ^ 2)) c,
    integral_gaussian]
  have h2 : Real.pi / (1 / (2 * s ^ 2 * ε ^ 2)) = 2 * Real.pi * (s * ε) ^ 2 := by
    field_simp
  rw [h2, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- The substitution `w = cos θ cosh y`. -/
theorem integral_ellipseWeight_mul_sin_le {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) (E y : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, ellipseWeight ε s E y θ * Real.sin θ
      ≤ √(2 * Real.pi) * (s * ε) / Real.cosh y := by
  have hch : 0 < Real.cosh y := Real.cosh_pos y
  set g : ℝ → ℝ := fun u ↦ Real.exp (-(u - s * E) ^ 2 / (2 * s ^ 2 * ε ^ 2)) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hsub := integral_comp_mul_deriv (a := 0) (b := Real.pi)
    (f := fun θ ↦ Real.cos θ * Real.cosh y) (f' := fun θ ↦ -Real.sin θ * Real.cosh y) (g := g)
    (fun θ _ ↦ (Real.hasDerivAt_cos θ).mul_const _) (by fun_prop) hgc
  simp only [Real.cos_zero, Real.cos_pi, one_mul, neg_one_mul, Function.comp] at hsub
  have hL : ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ * Real.cosh y) * (-Real.sin θ * Real.cosh y)
      = -Real.cosh y * ∫ θ in (0 : ℝ)..Real.pi, ellipseWeight ε s E y θ * Real.sin θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [hg, ellipseWeight]
    ring
  rw [hL, intervalIntegral.integral_symm (-Real.cosh y) (Real.cosh y)] at hsub
  have hint : ∫ u in (-Real.cosh y)..Real.cosh y, g u ≤ √(2 * Real.pi) * (s * ε) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_gauss_shift hε hs (s * E)]
    exact setIntegral_le_integral (integrable_gauss_shift hε hs (s * E))
      (ae_of_all _ fun u ↦ (Real.exp_pos _).le)
  rw [le_div_iff₀ hch]
  nlinarith

/-- The pointwise bound behind the split at `|cos θ| = (1 + |sE|)/2`. -/
theorem ellipseWeight_le {ε s E : ℝ} (hε : 0 < ε) (hs : 0 < s) (hE : |s * E| < 1) (y : ℝ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    ellipseWeight ε s E y θ
      ≤ 2 / √((1 - |s * E|) * (3 + |s * E|)) * (ellipseWeight ε s E y θ * Real.sin θ)
        + Real.exp (-(1 - |s * E|) ^ 2 / (8 * s ^ 2 * ε ^ 2)) := by
  have ha0 : 0 ≤ |s * E| := abs_nonneg _
  have hm : 0 < √((1 - |s * E|) * (3 + |s * E|)) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  have hw := ellipseWeight_pos ε s E y θ
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
  by_cases hc : |Real.cos θ| ≤ (1 + |s * E|) / 2
  · have h1 := sin_ge_of_abs_cos_le hθ0 hθπ hc
    have h2 : 1 ≤ 2 / √((1 - |s * E|) * (3 + |s * E|)) * Real.sin θ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]
      linarith
    have h3 : ellipseWeight ε s E y θ
        ≤ 2 / √((1 - |s * E|) * (3 + |s * E|)) * (ellipseWeight ε s E y θ * Real.sin θ) := by
      calc ellipseWeight ε s E y θ = ellipseWeight ε s E y θ * 1 := (mul_one _).symm
        _ ≤ ellipseWeight ε s E y θ * (2 / √((1 - |s * E|) * (3 + |s * E|)) * Real.sin θ) :=
            mul_le_mul_of_nonneg_left h2 hw.le
        _ = _ := by ring
    linarith [Real.exp_pos (-(1 - |s * E|) ^ 2 / (8 * s ^ 2 * ε ^ 2))]
  · push Not at hc
    have h1 := exp_far_le hε hs hE (Real.one_le_cosh y) hc
    have h2 : 0 ≤ 2 / √((1 - |s * E|) * (3 + |s * E|)) * (ellipseWeight ε s E y θ * Real.sin θ) := by
      positivity
    unfold ellipseWeight at *
    linarith

/-- The integral of `ellipseWeight` over `[0, π]`. -/
theorem integral_ellipseWeight_le {ε s E : ℝ} (hε : 0 < ε) (hs : 0 < s) (hE : |s * E| < 1)
    (y : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, ellipseWeight ε s E y θ
      ≤ 2 / √((1 - |s * E|) * (3 + |s * E|)) * (√(2 * Real.pi) * (s * ε) / Real.cosh y)
        + Real.pi * Real.exp (-(1 - |s * E|) ^ 2 / (8 * s ^ 2 * ε ^ 2)) := by
  have hm : 0 < √((1 - |s * E|) * (3 + |s * E|)) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith [abs_nonneg (s * E)]))
  have hc1 : Continuous fun θ ↦ ellipseWeight ε s E y θ * Real.sin θ :=
    (continuous_ellipseWeight ε s E y).mul Real.continuous_sin
  have hcont : Continuous fun θ : ℝ ↦
      2 / √((1 - |s * E|) * (3 + |s * E|)) * (ellipseWeight ε s E y θ * Real.sin θ)
        + Real.exp (-(1 - |s * E|) ^ 2 / (8 * s ^ 2 * ε ^ 2)) :=
    (hc1.const_mul _).add continuous_const
  have hmono : ∫ θ in (0 : ℝ)..Real.pi, ellipseWeight ε s E y θ
      ≤ ∫ θ in (0 : ℝ)..Real.pi,
        (2 / √((1 - |s * E|) * (3 + |s * E|)) * (ellipseWeight ε s E y θ * Real.sin θ)
          + Real.exp (-(1 - |s * E|) ^ 2 / (8 * s ^ 2 * ε ^ 2))) :=
    intervalIntegral.integral_mono_on Real.pi_pos.le
      ((continuous_ellipseWeight ε s E y).intervalIntegrable 0 Real.pi)
      (hcont.intervalIntegrable 0 Real.pi) (fun θ hθ ↦ ellipseWeight_le hε hs hE y hθ.1 hθ.2)
  have hsplit : ∫ θ in (0 : ℝ)..Real.pi,
        (2 / √((1 - |s * E|) * (3 + |s * E|)) * (ellipseWeight ε s E y θ * Real.sin θ)
          + Real.exp (-(1 - |s * E|) ^ 2 / (8 * s ^ 2 * ε ^ 2)))
      = 2 / √((1 - |s * E|) * (3 + |s * E|))
          * (∫ θ in (0 : ℝ)..Real.pi, ellipseWeight ε s E y θ * Real.sin θ)
        + Real.pi * Real.exp (-(1 - |s * E|) ^ 2 / (8 * s ^ 2 * ε ^ 2)) := by
    rw [intervalIntegral.integral_add ((hc1.const_mul _).intervalIntegrable 0 Real.pi)
      (continuous_const.intervalIntegrable 0 Real.pi), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [hsplit] at hmono
  have h2 := integral_ellipseWeight_mul_sin_le hε hs E y
  have h3 : 2 / √((1 - |s * E|) * (3 + |s * E|))
        * (∫ θ in (0 : ℝ)..Real.pi, ellipseWeight ε s E y θ * Real.sin θ)
      ≤ 2 / √((1 - |s * E|) * (3 + |s * E|)) * (√(2 * Real.pi) * (s * ε) / Real.cosh y) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

open Complex in
/-- The integrand `f_E(cos θ) e^{-inθ}` as an entire function of `θ`. -/
noncomputable def chebIntegrand (ε s E : ℝ) (n : ℕ) (θ : ℂ) : ℂ :=
  gaussC ε s E (Complex.cos θ) * cexp (-(I * n * θ))

open Complex in
theorem differentiable_chebIntegrand (ε s E : ℝ) (n : ℕ) :
    Differentiable ℂ (chebIntegrand ε s E n) := by
  unfold chebIntegrand gaussC
  fun_prop

open Complex in
theorem chebIntegrand_add_two_pi (ε s E : ℝ) (n : ℕ) (θ : ℂ) :
    chebIntegrand ε s E n (θ + 2 * Real.pi) = chebIntegrand ε s E n θ := by
  unfold chebIntegrand
  rw [Complex.cos_add_two_pi]
  congr 1
  have h : -(I * n * (θ + 2 * Real.pi)) = -(I * n * θ) + ((-(n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

open Complex in
/-- The contour shift: by Cauchy's theorem on a rectangle and periodicity, `θ` may be replaced
by `θ - iy`. -/
theorem integral_chebIntegrand_shift (ε s E : ℝ) (n : ℕ) (y : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, chebIntegrand ε s E n (θ : ℂ)
      = ∫ θ in (-Real.pi)..Real.pi, chebIntegrand ε s E n ((θ : ℂ) - y * I) := by
  have h : (∫ x : ℝ in (-Real.pi)..Real.pi, chebIntegrand ε s E n (x + ((0 : ℝ) : ℂ) * I))
      - (∫ x : ℝ in (-Real.pi)..Real.pi, chebIntegrand ε s E n (x + ((-y : ℝ) : ℂ) * I))
      + I • (∫ t : ℝ in (0 : ℝ)..(-y), chebIntegrand ε s E n (((Real.pi : ℝ) : ℂ) + t * I))
      - I • (∫ t : ℝ in (0 : ℝ)..(-y), chebIntegrand ε s E n (((-Real.pi : ℝ) : ℂ) + t * I)) = 0 :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn (chebIntegrand ε s E n)
      ⟨-Real.pi, 0⟩ ⟨Real.pi, -y⟩ (differentiable_chebIntegrand ε s E n).differentiableOn
  have hv : ∀ t : ℝ, chebIntegrand ε s E n (((Real.pi : ℝ) : ℂ) + t * I)
      = chebIntegrand ε s E n (((-Real.pi : ℝ) : ℂ) + t * I) := by
    intro t
    rw [← chebIntegrand_add_two_pi ε s E n (((-Real.pi : ℝ) : ℂ) + t * I)]
    congr 1
    push_cast
    ring
  simp only [hv, ofReal_zero, zero_mul, add_zero, add_sub_cancel_right] at h
  have h2 : ∀ x : ℝ, chebIntegrand ε s E n ((x : ℂ) + ((-y : ℝ) : ℂ) * I)
      = chebIntegrand ε s E n ((x : ℂ) - y * I) := by
    intro x
    congr 1
    push_cast
    ring
  simp only [h2] at h
  exact sub_eq_zero.mp h

/-- The Chebyshev coefficients (chebcoeff) of `x ↦ δ_ε(E - x/s)`. -/
noncomputable def chebCoeff (ε s E : ℝ) (n : ℕ) : ℝ :=
  (if n = 0 then 1 else 2) / Real.pi
    * ∫ θ in (0 : ℝ)..Real.pi, gauss ε (E - Real.cos θ / s) * Real.cos (n * θ)

open Complex in
theorem gaussC_ofReal (ε s E x : ℝ) : gaussC ε s E (x : ℂ) = ((gauss ε (E - x / s) : ℝ) : ℂ) := by
  rw [gaussC, gauss]
  push_cast
  rfl

open Complex in
theorem continuous_chebIntegrand (ε s E : ℝ) (n : ℕ) : Continuous (chebIntegrand ε s E n) :=
  (differentiable_chebIntegrand ε s E n).continuous

open Complex in
/-- `∫_{-π}^{π} f_E(cos θ) e^{-inθ} dθ = 2 ∫_0^π δ_ε(E - cos θ / s) cos(nθ) dθ`. -/
theorem integral_chebIntegrand_eq (ε s E : ℝ) (n : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, chebIntegrand ε s E n (θ : ℂ)
      = 2 * ((∫ θ in (0 : ℝ)..Real.pi, gauss ε (E - Real.cos θ / s) * Real.cos (n * θ) : ℝ) : ℂ) := by
  have hc : Continuous fun θ : ℝ ↦ chebIntegrand ε s E n (θ : ℂ) :=
    (continuous_chebIntegrand ε s E n).comp continuous_ofReal
  have hc' : Continuous fun θ : ℝ ↦ chebIntegrand ε s E n ((-θ : ℝ) : ℂ) :=
    (continuous_chebIntegrand ε s E n).comp (continuous_ofReal.comp continuous_neg)
  have hsplit : ∫ θ in (-Real.pi)..Real.pi, chebIntegrand ε s E n (θ : ℂ)
      = (∫ θ in (-Real.pi)..(0 : ℝ), chebIntegrand ε s E n (θ : ℂ))
        + ∫ θ in (0 : ℝ)..Real.pi, chebIntegrand ε s E n (θ : ℂ) :=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  have hneg : ∫ θ in (-Real.pi)..(0 : ℝ), chebIntegrand ε s E n (θ : ℂ)
      = ∫ θ in (0 : ℝ)..Real.pi, chebIntegrand ε s E n ((-θ : ℝ) : ℂ) := by
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi)
      (fun θ : ℝ ↦ chebIntegrand ε s E n (θ : ℂ))
    rw [neg_zero] at this
    exact this.symm
  have hsum : ∀ θ : ℝ, chebIntegrand ε s E n ((-θ : ℝ) : ℂ) + chebIntegrand ε s E n (θ : ℂ)
      = 2 * ((gauss ε (E - Real.cos θ / s) * Real.cos (n * θ) : ℝ) : ℂ) := by
    intro θ
    have h1 : Complex.cos ((-θ : ℝ) : ℂ) = ((Real.cos θ : ℝ) : ℂ) := by
      rw [ofReal_neg, Complex.cos_neg, Complex.ofReal_cos]
    have h2 : Complex.cos (θ : ℂ) = ((Real.cos θ : ℝ) : ℂ) := (Complex.ofReal_cos θ).symm
    have h3 : cexp (-(I * n * ((-θ : ℝ) : ℂ))) + cexp (-(I * n * (θ : ℂ)))
        = 2 * ((Real.cos (n * θ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.two_cos]
      congr 2 <;> (push_cast; ring)
    unfold chebIntegrand
    rw [h1, h2, gaussC_ofReal, ← mul_add, h3]
    push_cast
    ring
  rw [hsplit, hneg, ← intervalIntegral.integral_add (hc'.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  simp_rw [hsum]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]

open Complex in
/-- For `n ≥ 1`, `c_n = (1/π) ∫_{-π}^{π} f_E(cos θ) e^{-inθ} dθ`. -/
theorem chebCoeff_eq_integral (ε s E : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ((chebCoeff ε s E n : ℝ) : ℂ)
      = 1 / Real.pi * ∫ θ in (-Real.pi)..Real.pi, chebIntegrand ε s E n (θ : ℂ) := by
  have hn0 : ¬ n = 0 := by omega
  rw [integral_chebIntegrand_eq, chebCoeff]
  simp only [hn0, ↓reduceIte]
  push_cast
  ring

open Complex in
theorem norm_chebIntegrand_shift_le {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) (E : ℝ) (n : ℕ)
    (y θ : ℝ) :
    ‖chebIntegrand ε s E n ((θ : ℂ) - y * I)‖
      ≤ Real.exp (Real.sinh y ^ 2 / (2 * s ^ 2 * ε ^ 2)) / (ε * √(2 * Real.pi))
        * Real.exp (-(n * y)) * ellipseWeight ε s E y θ := by
  have he : -(I * (n : ℂ) * ((θ : ℂ) - y * I)) = ((-(n * y) : ℝ) : ℂ) + ((-(n * θ) : ℝ) : ℂ) * I := by
    push_cast
    linear_combination ((n : ℂ) * y) * I_sq
  have hn : ‖cexp (-(I * (n : ℂ) * ((θ : ℂ) - y * I)))‖ = Real.exp (-(n * y)) := by
    rw [he, Complex.norm_exp]
    simp
  rw [chebIntegrand, Complex.norm_mul, hn]
  have h1 := norm_gaussC_cos_le hε hs E θ y
  have h2 : 0 ≤ Real.exp (-(n * y)) := (Real.exp_pos _).le
  calc ‖gaussC ε s E (Complex.cos ((θ : ℂ) - y * I))‖ * Real.exp (-(n * y))
      ≤ (Real.exp (Real.sinh y ^ 2 / (2 * s ^ 2 * ε ^ 2)) / (ε * √(2 * Real.pi))
        * Real.exp (-(Real.cos θ * Real.cosh y - s * E) ^ 2 / (2 * s ^ 2 * ε ^ 2)))
        * Real.exp (-(n * y)) := mul_le_mul_of_nonneg_right h1 h2
    _ = _ := by rw [ellipseWeight]; ring

theorem integral_ellipseWeight_symm (ε s E y : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, ellipseWeight ε s E y θ
      = 2 * ∫ θ in (0 : ℝ)..Real.pi, ellipseWeight ε s E y θ := by
  have hc := continuous_ellipseWeight ε s E y
  have hsplit : ∫ θ in (-Real.pi)..Real.pi, ellipseWeight ε s E y θ
      = (∫ θ in (-Real.pi)..(0 : ℝ), ellipseWeight ε s E y θ)
        + ∫ θ in (0 : ℝ)..Real.pi, ellipseWeight ε s E y θ :=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  have hneg : ∫ θ in (-Real.pi)..(0 : ℝ), ellipseWeight ε s E y θ
      = ∫ θ in (0 : ℝ)..Real.pi, ellipseWeight ε s E y θ := by
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi)
      (fun θ : ℝ ↦ ellipseWeight ε s E y θ)
    rw [neg_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [ellipseWeight, Real.cos_neg]
  rw [hsplit, hneg]
  ring

open Complex in
/-- **The bound of one Chebyshev coefficient** (proof of Proposition S2.1): for `n ≥ 1` and
every real `y`,
`|c_n(E)| ≤ (2s/π) [2/(cosh y √((1-|sE|)(3+|sE|))) + √(π/2)/(sε) e^{-(1-|sE|)²/(8s²ε²)}]
  e^{sinh² y/(2s²ε²)} e^{-ny}`. -/
theorem abs_chebCoeff_le {ε s E : ℝ} (hε : 0 < ε) (hs : 0 < s) (hE : |s * E| < 1) {n : ℕ}
    (hn : 1 ≤ n) (y : ℝ) :
    |chebCoeff ε s E n|
      ≤ 2 * s / Real.pi * (2 / (Real.cosh y * √((1 - |s * E|) * (3 + |s * E|)))
          + √(Real.pi / 2) / (s * ε) * Real.exp (-((1 - |s * E|) ^ 2 / (8 * s ^ 2 * ε ^ 2))))
        * Real.exp (Real.sinh y ^ 2 / (2 * s ^ 2 * ε ^ 2)) * Real.exp (-(n * y)) := by
  have hπ := Real.pi_pos
  have hm : 0 < √((1 - |s * E|) * (3 + |s * E|)) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith [abs_nonneg (s * E)]))
  have hch : 0 < Real.cosh y := Real.cosh_pos y
  set K : ℝ := Real.exp (Real.sinh y ^ 2 / (2 * s ^ 2 * ε ^ 2)) / (ε * √(2 * Real.pi))
    * Real.exp (-(n * y)) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hcw := continuous_ellipseWeight ε s E y
  have hcs : Continuous fun θ : ℝ ↦ chebIntegrand ε s E n ((θ : ℂ) - y * I) :=
    (continuous_chebIntegrand ε s E n).comp (continuous_ofReal.sub continuous_const)
  have h1 : |chebCoeff ε s E n|
      = 1 / Real.pi * ‖∫ θ in (-Real.pi)..Real.pi, chebIntegrand ε s E n ((θ : ℂ) - y * I)‖ := by
    have hnorm : ‖((chebCoeff ε s E n : ℝ) : ℂ)‖ = |chebCoeff ε s E n| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm, chebCoeff_eq_integral ε s E hn, integral_chebIntegrand_shift ε s E n y,
      Complex.norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hπ.le]
  have h2 : ‖∫ θ in (-Real.pi)..Real.pi, chebIntegrand ε s E n ((θ : ℂ) - y * I)‖
      ≤ ∫ θ in (-Real.pi)..Real.pi, K * ellipseWeight ε s E y θ := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
    refine intervalIntegral.integral_mono_on (by linarith) (hcs.norm.intervalIntegrable _ _)
      ((hcw.const_mul K).intervalIntegrable _ _) fun θ _ ↦ ?_
    exact norm_chebIntegrand_shift_le hε hs E n y θ
  have h3 : ∫ θ in (-Real.pi)..Real.pi, K * ellipseWeight ε s E y θ
      = 2 * K * ∫ θ in (0 : ℝ)..Real.pi, ellipseWeight ε s E y θ := by
    rw [intervalIntegral.integral_const_mul, integral_ellipseWeight_symm]
    ring
  have h4 := integral_ellipseWeight_le hε hs hE y
  have hsq : √(Real.pi / 2) * √(2 * Real.pi) = Real.pi := by
    rw [← Real.sqrt_mul (by positivity)]
    have : Real.pi / 2 * (2 * Real.pi) = Real.pi ^ 2 := by ring
    rw [this, Real.sqrt_sq hπ.le]
  have hsq2 : √(2 * Real.pi) * √(2 * Real.pi) = 2 * Real.pi := Real.mul_self_sqrt (by positivity)
  have h2π : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hhalf : √(Real.pi / 2) = Real.pi / √(2 * Real.pi) := by
    rw [eq_div_iff h2π.ne']; exact hsq
  calc |chebCoeff ε s E n|
      = 1 / Real.pi * ‖∫ θ in (-Real.pi)..Real.pi, chebIntegrand ε s E n ((θ : ℂ) - y * I)‖ := h1
    _ ≤ 1 / Real.pi * (2 * K * ∫ θ in (0 : ℝ)..Real.pi, ellipseWeight ε s E y θ) := by
        rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ 1 / Real.pi * (2 * K * (2 / √((1 - |s * E|) * (3 + |s * E|))
          * (√(2 * Real.pi) * (s * ε) / Real.cosh y)
          + Real.pi * Real.exp (-(1 - |s * E|) ^ 2 / (8 * s ^ 2 * ε ^ 2)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity))
          (by positivity)
    _ = _ := by
        rw [hK, hhalf, neg_div]
        field_simp

/-- **Proposition S2.1** (tail of the Chebyshev series of `δ_ε`). For `|sE| < 1` and `P ≥ 1`,
the tail `∑_{n ≥ P} |c_n(E)|` converges and satisfies the bound (tailbound). -/
theorem chebCoeff_tail_le {ε s E : ℝ} (hε : 0 < ε) (hs : 0 < s) (hE : |s * E| < 1) {P : ℕ}
    (hP : 1 ≤ P) :
    Summable (fun n : ℕ ↦ |chebCoeff ε s E (n + P)|) ∧
      ∑' n : ℕ, |chebCoeff ε s E (n + P)|
        ≤ 2 * s / Real.pi * (2 / (Real.cosh (P * s ^ 2 * ε ^ 2) * √((1 - |s * E|) * (3 + |s * E|)))
            + √(Real.pi / 2) / (s * ε) * Real.exp (-((1 - |s * E|) ^ 2 / (8 * s ^ 2 * ε ^ 2))))
          * (1 / (1 - Real.exp (-(P * s ^ 2 * ε ^ 2))))
          * Real.exp (Real.sinh (P * s ^ 2 * ε ^ 2) ^ 2 / (2 * s ^ 2 * ε ^ 2)
              - P ^ 2 * s ^ 2 * ε ^ 2) := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  set y : ℝ := P * s ^ 2 * ε ^ 2 with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  set B : ℝ := 2 * s / Real.pi * (2 / (Real.cosh y * √((1 - |s * E|) * (3 + |s * E|)))
      + √(Real.pi / 2) / (s * ε) * Real.exp (-((1 - |s * E|) ^ 2 / (8 * s ^ 2 * ε ^ 2))))
    * Real.exp (Real.sinh y ^ 2 / (2 * s ^ 2 * ε ^ 2)) with hB
  have hbound : ∀ n : ℕ, |chebCoeff ε s E (n + P)| ≤ B * Real.exp (-((n + P : ℕ) * y)) :=
    fun n ↦ abs_chebCoeff_le hε hs hE (by omega) y
  have hsum : Summable fun n : ℕ ↦ B * Real.exp (-((n + P : ℕ) * y)) :=
    (summable_exp_tail hy0 P).mul_left B
  have hsumm : Summable fun n : ℕ ↦ |chebCoeff ε s E (n + P)| :=
    Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) hbound hsum
  refine ⟨hsumm, ?_⟩
  have h1 : 1 - Real.exp (-y) ≠ 0 := by
    have : Real.exp (-y) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  calc ∑' n : ℕ, |chebCoeff ε s E (n + P)|
      ≤ ∑' n : ℕ, B * Real.exp (-((n + P : ℕ) * y)) := hsumm.tsum_le_tsum hbound hsum
    _ = B * (Real.exp (-(P * y)) / (1 - Real.exp (-y))) := by
        rw [tsum_mul_left, tsum_exp_tail hy0 P]
    _ = _ := by
        have hPy : (P : ℝ) * y = P ^ 2 * s ^ 2 * ε ^ 2 := by rw [hy]; ring
        have hexp : Real.exp (Real.sinh y ^ 2 / (2 * s ^ 2 * ε ^ 2) - P ^ 2 * s ^ 2 * ε ^ 2)
            = Real.exp (Real.sinh y ^ 2 / (2 * s ^ 2 * ε ^ 2)) * Real.exp (-(P * y)) := by
          rw [← Real.exp_add]; congr 1; rw [hPy]; ring
        rw [hB, hexp]
        ring

/-- **Lemma 2.6, second inequality.** Under `Psε ≥ 1`, `P²s³ε³ ≤ 1` and `|sE| ≤ 1/2`,
`∑_{n ≥ P} |c_n(E)| ≤ 20/(π P s ε²) e^{-P²s²ε²/2}`. -/
theorem chebCoeff_tail_le_gaussian {ε s E : ℝ} (hε : 0 < ε) (hs : 0 < s) (hE : |s * E| ≤ 1 / 2)
    {P : ℕ} (hP1 : 1 ≤ P * s * ε) (hP2 : (P : ℝ) ^ 2 * s ^ 3 * ε ^ 3 ≤ 1) :
    ∑' n : ℕ, |chebCoeff ε s E (n + P)|
      ≤ 20 / (Real.pi * P * s * ε ^ 2) * Real.exp (-(P ^ 2 * s ^ 2 * ε ^ 2 / 2)) := by
  have hP : 1 ≤ P := by
    rcases Nat.eq_zero_or_pos P with h0 | hpos
    · rw [h0] at hP1; norm_num at hP1
    · exact hpos
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  exact (chebCoeff_tail_le hε hs (by linarith) hP).2.trans
    (tail_simplify s ε |s * E| P hs hε hP0 (abs_nonneg _) hE hP1 hP2)

end DosProofs
