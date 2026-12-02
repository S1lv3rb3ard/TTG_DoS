import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral

/-!
# Step 5: the Gaussian on the contour

* `delta ε s = (1 / (ε √(2π))) exp(-s² / (2 ε²))` is the Gaussian `δ_ε` of (2.19).
* `integral_delta`: its integral is `1`; `integral_delta_Ioi`: over a half-line it is `1 / 2`.
* `integral_indicator_delta_le`: the tail `∫_{|s| ≥ a} δ_ε(s) ds ≤ exp(-a² / (2 ε²))`, the bound
  on `erfc` used for the part `C₋` of the contour.
* `gaussC ε E w` is the entire function `w ↦ δ_ε(E - w)`, and `norm_gaussC` gives its absolute
  value on the line `Im w = y`: `δ_ε(E - t) exp(y² / (2 ε²))`, which is `e^{1/2} δ_ε(E - t)` on the
  horizontal sides `y = ± ε` of the contour.
-/

namespace WTruncation

open Real MeasureTheory Set

/-- The Gaussian `δ_ε` of (2.19). -/
noncomputable def delta (ε s : ℝ) : ℝ := 1 / (ε * √(2 * π)) * exp (-(s ^ 2) / (2 * ε ^ 2))

theorem delta_eq (ε s : ℝ) :
    delta ε s = 1 / (ε * √(2 * π)) * exp (-(1 / (2 * ε ^ 2)) * s ^ 2) := by
  unfold delta
  congr 2
  ring

theorem delta_nonneg {ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 ≤ delta ε s := by
  unfold delta
  positivity

theorem delta_neg (ε s : ℝ) : delta ε (-s) = delta ε s := by
  unfold delta
  rw [neg_sq]

theorem delta_le {ε : ℝ} (hε : 0 < ε) (s : ℝ) : delta ε s ≤ 1 / (ε * √(2 * π)) := by
  unfold delta
  have h : exp (-(s ^ 2) / (2 * ε ^ 2)) ≤ 1 := by
    rw [exp_le_one_iff]
    have : 0 ≤ s ^ 2 / (2 * ε ^ 2) := by positivity
    rw [neg_div]
    linarith
  have hc : 0 ≤ 1 / (ε * √(2 * π)) := by positivity
  calc 1 / (ε * √(2 * π)) * exp (-(s ^ 2) / (2 * ε ^ 2)) ≤ 1 / (ε * √(2 * π)) * 1 :=
        mul_le_mul_of_nonneg_left h hc
    _ = 1 / (ε * √(2 * π)) := mul_one _

theorem sqrt_pi_div {ε : ℝ} (hε : 0 < ε) : √(π / (1 / (2 * ε ^ 2))) = ε * √(2 * π) := by
  have e : π / (1 / (2 * ε ^ 2)) = ε ^ 2 * (2 * π) := by
    field_simp
  rw [e, sqrt_mul (sq_nonneg ε), sqrt_sq hε.le]

theorem integrable_delta {ε : ℝ} (hε : 0 < ε) : Integrable (delta ε) := by
  have h := (integrable_exp_neg_mul_sq (b := 1 / (2 * ε ^ 2)) (by positivity)).const_mul
    (1 / (ε * √(2 * π)))
  exact h.congr (Filter.Eventually.of_forall fun s ↦ (delta_eq ε s).symm)

theorem integral_delta {ε : ℝ} (hε : 0 < ε) : ∫ s, delta ε s = 1 := by
  simp_rw [delta_eq]
  rw [integral_const_mul, integral_gaussian, sqrt_pi_div hε]
  have : ε * √(2 * π) ≠ 0 := by positivity
  field_simp

theorem integral_delta_Ioi {ε : ℝ} (hε : 0 < ε) : ∫ s in Ioi (0 : ℝ), delta ε s = 1 / 2 := by
  simp_rw [delta_eq]
  rw [integral_const_mul, integral_gaussian_Ioi, sqrt_pi_div hε]
  have : ε * √(2 * π) ≠ 0 := by positivity
  field_simp

/-- For `0 ≤ a ≤ s`, `δ_ε(s) ≤ exp(-a² / (2 ε²)) δ_ε(s - a)`. -/
theorem delta_shift_le {ε a s : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (hs : a ≤ s) :
    delta ε s ≤ exp (-(a ^ 2) / (2 * ε ^ 2)) * delta ε (s - a) := by
  unfold delta
  have hc : 0 ≤ 1 / (ε * √(2 * π)) := by positivity
  have h : exp (-(s ^ 2) / (2 * ε ^ 2))
      ≤ exp (-(a ^ 2) / (2 * ε ^ 2)) * exp (-((s - a) ^ 2) / (2 * ε ^ 2)) := by
    rw [← exp_add, exp_le_exp, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hs)]
  calc 1 / (ε * √(2 * π)) * exp (-(s ^ 2) / (2 * ε ^ 2))
      ≤ 1 / (ε * √(2 * π))
          * (exp (-(a ^ 2) / (2 * ε ^ 2)) * exp (-((s - a) ^ 2) / (2 * ε ^ 2))) :=
        mul_le_mul_of_nonneg_left h hc
    _ = exp (-(a ^ 2) / (2 * ε ^ 2))
          * (1 / (ε * √(2 * π)) * exp (-((s - a) ^ 2) / (2 * ε ^ 2))) := by ring

/-- The tail of the Gaussian: `∫_{|s| ≥ a} δ_ε(s) ds ≤ exp(-a² / (2 ε²))`. -/
theorem integral_indicator_delta_le {ε a : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) :
    ∫ s, indicator {s : ℝ | a ≤ |s|} (delta ε) s ≤ exp (-(a ^ 2) / (2 * ε ^ 2)) := by
  set ψ : ℝ → ℝ := indicator (Ici 0) (delta ε) with hψ
  have hψ_nonneg : ∀ s, 0 ≤ ψ s := fun s ↦ indicator_nonneg (fun s _ ↦ delta_nonneg hε s) s
  have hψ_int : Integrable ψ := (integrable_delta hε).indicator measurableSet_Ici
  have hψ_val : ∫ s, ψ s = 1 / 2 := by
    rw [hψ, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_delta_Ioi hε]
  have hpt : ∀ s, indicator {s : ℝ | a ≤ |s|} (delta ε) s
      ≤ exp (-(a ^ 2) / (2 * ε ^ 2)) * (ψ (s - a) + ψ (-(s + a))) := by
    intro s
    have he : 0 ≤ exp (-(a ^ 2) / (2 * ε ^ 2)) := (exp_pos _).le
    by_cases h : a ≤ |s|
    · rw [indicator_of_mem (by exact h)]
      rcases le_abs.mp h with h1 | h1
      · have e : ψ (s - a) = delta ε (s - a) := indicator_of_mem (by simpa using h1) _
        calc delta ε s ≤ exp (-(a ^ 2) / (2 * ε ^ 2)) * delta ε (s - a) :=
              delta_shift_le hε ha h1
          _ ≤ exp (-(a ^ 2) / (2 * ε ^ 2)) * (ψ (s - a) + ψ (-(s + a))) := by
              rw [← e]
              exact mul_le_mul_of_nonneg_left (by linarith [hψ_nonneg (-(s + a))]) he
      · have e : ψ (-(s + a)) = delta ε (-s - a) := by
          rw [neg_add']
          exact indicator_of_mem (by simpa using h1) _
        calc delta ε s = delta ε (-s) := (delta_neg ε s).symm
          _ ≤ exp (-(a ^ 2) / (2 * ε ^ 2)) * delta ε (-s - a) := delta_shift_le hε ha h1
          _ ≤ exp (-(a ^ 2) / (2 * ε ^ 2)) * (ψ (s - a) + ψ (-(s + a))) := by
              rw [← e]
              exact mul_le_mul_of_nonneg_left (by linarith [hψ_nonneg (s - a)]) he
    · rw [indicator_of_notMem (by exact h)]
      exact mul_nonneg he (add_nonneg (hψ_nonneg _) (hψ_nonneg _))
  have hmeas : MeasurableSet {s : ℝ | a ≤ |s|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hi1 : Integrable fun s ↦ ψ (s - a) := hψ_int.comp_sub_right a
  have hi2 : Integrable fun s ↦ ψ (-(s + a)) := (hψ_int.comp_neg).comp_add_right a
  have e1 : ∫ s, ψ (s - a) = 1 / 2 := by
    rw [integral_sub_right_eq_self ψ a, hψ_val]
  have e2 : ∫ s, ψ (-(s + a)) = 1 / 2 := by
    rw [integral_add_right_eq_self (fun u ↦ ψ (-u)) a, integral_neg_eq_self ψ volume, hψ_val]
  calc ∫ s, indicator {s : ℝ | a ≤ |s|} (delta ε) s
      ≤ ∫ s, exp (-(a ^ 2) / (2 * ε ^ 2)) * (ψ (s - a) + ψ (-(s + a))) :=
        integral_mono ((integrable_delta hε).indicator hmeas) ((hi1.add hi2).const_mul _) hpt
    _ = exp (-(a ^ 2) / (2 * ε ^ 2)) := by
        rw [integral_const_mul, integral_add hi1 hi2, e1, e2]
        norm_num

/-- The entire function `w ↦ δ_ε(E - w)`. -/
noncomputable def gaussC (ε E : ℝ) (w : ℂ) : ℂ :=
  ((1 / (ε * √(2 * π)) : ℝ) : ℂ) * Complex.exp (-((E - w) ^ 2) / (2 * ε ^ 2))

theorem differentiable_gaussC (ε E : ℝ) : Differentiable ℂ (gaussC ε E) := by
  unfold gaussC
  fun_prop

/-- On the real axis `gaussC ε E` is `δ_ε(E - t)`. -/
theorem gaussC_ofReal (ε E t : ℝ) : gaussC ε E t = (delta ε (E - t) : ℂ) := by
  unfold gaussC delta
  push_cast
  rfl

/-- The absolute value of `δ_ε(E - w)` at `w = t + i y`. -/
theorem norm_gaussC {ε : ℝ} (hε : 0 < ε) (E t y : ℝ) :
    ‖gaussC ε E (t + y * Complex.I)‖ = delta ε (E - t) * exp (y ^ 2 / (2 * ε ^ 2)) := by
  unfold gaussC delta
  have hc : 0 ≤ 1 / (ε * √(2 * π)) := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, Complex.norm_exp, mul_assoc, ← exp_add]
  congr 2
  have e : (-((E - (t + y * Complex.I)) ^ 2) / (2 * (ε : ℂ) ^ 2))
      = ((-((E - t) ^ 2 - y ^ 2) / (2 * ε ^ 2) : ℝ) : ℂ)
        + ((2 * (E - t) * y / (2 * ε ^ 2) : ℝ) : ℂ) * Complex.I := by
    push_cast
    have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero]
  ring

/-- On the horizontal sides and between them: `|δ_ε(E - t - i y)| ≤ e^{1/2} δ_ε(E - t)` for
`|y| ≤ ε`. -/
theorem norm_gaussC_le {ε : ℝ} (hε : 0 < ε) (E t : ℝ) {y : ℝ} (hy : |y| ≤ ε) :
    ‖gaussC ε E (t + y * Complex.I)‖ ≤ exp (1 / 2) * delta ε (E - t) := by
  rw [norm_gaussC hε, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (delta_nonneg hε _)
  rw [exp_le_exp, div_le_iff₀ (by positivity)]
  have : y ^ 2 ≤ ε ^ 2 := sq_le_sq' (by linarith [abs_le.mp hy]) (abs_le.mp hy).2
  linarith

end WTruncation
