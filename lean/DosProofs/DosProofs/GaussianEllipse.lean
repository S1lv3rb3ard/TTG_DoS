import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The Gaussian on a shifted contour (pointwise steps of Proposition S2.1)

`gaussC ε s E x = δ_ε(E - x/s)` for complex `x` is the entire function `f_E` of the manuscript.

* `cos_sub_mul_I`: `cos(θ - iy) = cos θ cosh y + i sin θ sinh y`.
* `norm_gaussC_cos`: the modulus of `f_E(cos(θ - iy))`.
* `norm_gaussC_cos_le`: the bound with `e^{sinh² y / (2 s² ε²)}`.
* `sin_ge_of_abs_cos_le`: `sin θ ≥ ½ √((1 - a)(3 + a))` where `|cos θ| ≤ (1 + a)/2`.
* `exp_far_le`: the bound of the exponential where `|cos θ| > (1 + |sE|)/2`.
* `tsum_exp_tail`: `∑_{n ≥ P} e^{-ny} = e^{-Py} / (1 - e^{-y})`.
-/

namespace DosProofs

open Complex

/-- `δ_ε(E - x/s)` for complex `x`. -/
noncomputable def gaussC (ε s E : ℝ) (x : ℂ) : ℂ :=
  ((1 / (ε * √(2 * Real.pi)) : ℝ) : ℂ) * exp (-((E : ℂ) - x / (s : ℂ)) ^ 2 / (2 * (ε : ℂ) ^ 2))

theorem cos_sub_mul_I (θ y : ℝ) :
    Complex.cos ((θ : ℂ) - (y : ℂ) * I)
      = ((Real.cos θ * Real.cosh y : ℝ) : ℂ) + ((Real.sin θ * Real.sinh y : ℝ) : ℂ) * I := by
  rw [Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I]
  push_cast
  ring

theorem gaussC_exponent_re {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) (E a b : ℝ) :
    (-((E : ℂ) - ((a : ℂ) + (b : ℂ) * I) / (s : ℂ)) ^ 2 / (2 * (ε : ℂ) ^ 2)).re
      = (b ^ 2 - (a - s * E) ^ 2) / (2 * s ^ 2 * ε ^ 2) := by
  have h1 : -((E : ℂ) - ((a : ℂ) + (b : ℂ) * I) / (s : ℂ)) ^ 2 / (2 * (ε : ℂ) ^ 2)
      = (((b ^ 2 - (a - s * E) ^ 2) / (2 * s ^ 2 * ε ^ 2) : ℝ) : ℂ)
        + (((s * E - a) * b / (s ^ 2 * ε ^ 2) : ℝ) : ℂ) * I := by
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    push_cast
    field_simp
    linear_combination (-(b : ℂ) ^ 2) * I_sq
  rw [h1, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

theorem norm_gaussC {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) (E a b : ℝ) :
    ‖gaussC ε s E ((a : ℂ) + (b : ℂ) * I)‖
      = 1 / (ε * √(2 * Real.pi)) * Real.exp ((b ^ 2 - (a - s * E) ^ 2) / (2 * s ^ 2 * ε ^ 2)) := by
  have h0 : (0 : ℝ) ≤ 1 / (ε * √(2 * Real.pi)) := by positivity
  rw [gaussC, Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, Complex.norm_exp,
    gaussC_exponent_re hε hs]

/-- The modulus of `f_E` on the shifted contour. -/
theorem norm_gaussC_cos {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) (E θ y : ℝ) :
    ‖gaussC ε s E (Complex.cos ((θ : ℂ) - (y : ℂ) * I))‖
      = 1 / (ε * √(2 * Real.pi)) * Real.exp (((Real.sin θ * Real.sinh y) ^ 2
          - (Real.cos θ * Real.cosh y - s * E) ^ 2) / (2 * s ^ 2 * ε ^ 2)) := by
  rw [cos_sub_mul_I, norm_gaussC hε hs]

/-- The bound of the modulus of `f_E` on the shifted contour used in the manuscript. -/
theorem norm_gaussC_cos_le {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) (E θ y : ℝ) :
    ‖gaussC ε s E (Complex.cos ((θ : ℂ) - (y : ℂ) * I))‖
      ≤ Real.exp (Real.sinh y ^ 2 / (2 * s ^ 2 * ε ^ 2)) / (ε * √(2 * Real.pi))
        * Real.exp (-(Real.cos θ * Real.cosh y - s * E) ^ 2 / (2 * s ^ 2 * ε ^ 2)) := by
  rw [norm_gaussC_cos hε hs]
  have hd : 0 < 2 * s ^ 2 * ε ^ 2 := by positivity
  have hsin : (Real.sin θ * Real.sinh y) ^ 2 ≤ Real.sinh y ^ 2 := by
    have := Real.sin_sq_le_one θ
    rw [mul_pow]
    nlinarith [sq_nonneg (Real.sinh y)]
  have hexp : Real.exp (((Real.sin θ * Real.sinh y) ^ 2
        - (Real.cos θ * Real.cosh y - s * E) ^ 2) / (2 * s ^ 2 * ε ^ 2))
      ≤ Real.exp (Real.sinh y ^ 2 / (2 * s ^ 2 * ε ^ 2))
        * Real.exp (-(Real.cos θ * Real.cosh y - s * E) ^ 2 / (2 * s ^ 2 * ε ^ 2)) := by
    rw [← Real.exp_add, Real.exp_le_exp, ← add_div, div_le_div_iff_of_pos_right hd]
    linarith
  have h0 : (0 : ℝ) ≤ 1 / (ε * √(2 * Real.pi)) := by positivity
  calc 1 / (ε * √(2 * Real.pi)) * Real.exp (((Real.sin θ * Real.sinh y) ^ 2
          - (Real.cos θ * Real.cosh y - s * E) ^ 2) / (2 * s ^ 2 * ε ^ 2))
      ≤ 1 / (ε * √(2 * Real.pi)) * (Real.exp (Real.sinh y ^ 2 / (2 * s ^ 2 * ε ^ 2))
        * Real.exp (-(Real.cos θ * Real.cosh y - s * E) ^ 2 / (2 * s ^ 2 * ε ^ 2))) :=
        mul_le_mul_of_nonneg_left hexp h0
    _ = _ := by ring

/-- Where `|cos θ| ≤ (1 + a)/2` on `[0, π]`, `sin θ ≥ ½ √((1 - a)(3 + a))`. -/
theorem sin_ge_of_abs_cos_le {a θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi)
    (hcos : |Real.cos θ| ≤ (1 + a) / 2) :
    √((1 - a) * (3 + a)) / 2 ≤ Real.sin θ := by
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
  have hsq : Real.cos θ ^ 2 ≤ ((1 + a) / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hcos 2
  have h1 : (1 - a) * (3 + a) ≤ (2 * Real.sin θ) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have h2 : √((1 - a) * (3 + a)) ≤ 2 * Real.sin θ := by
    calc √((1 - a) * (3 + a)) ≤ √((2 * Real.sin θ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 2 * Real.sin θ := Real.sqrt_sq (by positivity)
  linarith

/-- Where `|cos θ| > (1 + |sE|)/2`, the exponential is at most `e^{-(1-|sE|)²/(8 s² ε²)}`. -/
theorem exp_far_le {ε s E c ch : ℝ} (hε : 0 < ε) (hs : 0 < s) (hE : |s * E| < 1) (hch : 1 ≤ ch)
    (hc : (1 + |s * E|) / 2 < |c|) :
    Real.exp (-(c * ch - s * E) ^ 2 / (2 * s ^ 2 * ε ^ 2))
      ≤ Real.exp (-(1 - |s * E|) ^ 2 / (8 * s ^ 2 * ε ^ 2)) := by
  have hd : 0 < s ^ 2 * ε ^ 2 := by positivity
  have habs : (1 - |s * E|) / 2 ≤ |c * ch - s * E| := by
    have h1 : |c| ≤ |c * ch| := by
      rw [abs_mul, abs_of_pos (lt_of_lt_of_le one_pos hch)]
      nlinarith [abs_nonneg c]
    have h2 : |c * ch| - |s * E| ≤ |c * ch - s * E| := abs_sub_abs_le_abs_sub _ _
    linarith
  have hsq : ((1 - |s * E|) / 2) ^ 2 ≤ (c * ch - s * E) ^ 2 := by
    rw [← sq_abs (c * ch - s * E)]
    exact pow_le_pow_left₀ (by linarith) habs 2
  rw [Real.exp_le_exp, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- `∑_{n ≥ P} e^{-ny} = e^{-Py} / (1 - e^{-y})`. -/
theorem tsum_exp_tail {y : ℝ} (hy : 0 < y) (P : ℕ) :
    ∑' n : ℕ, Real.exp (-((n + P : ℕ) * y)) = Real.exp (-(P * y)) / (1 - Real.exp (-y)) := by
  have h1 : Real.exp (-y) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hterm : ∀ n : ℕ, Real.exp (-((n + P : ℕ) * y)) = Real.exp (-(P * y)) * Real.exp (-y) ^ n := by
    intro n
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le h1, div_eq_mul_inv]

theorem summable_exp_tail {y : ℝ} (hy : 0 < y) (P : ℕ) :
    Summable fun n : ℕ ↦ Real.exp (-((n + P : ℕ) * y)) := by
  have h1 : Real.exp (-y) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hterm : ∀ n : ℕ, Real.exp (-((n + P : ℕ) * y)) = Real.exp (-(P * y)) * Real.exp (-y) ^ n := by
    intro n
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le h1).mul_left _

end DosProofs
