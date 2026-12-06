import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Lemma 2.6 (Chebyshev approximation): from the tail bound (S2.178) to the bound of the lemma

Proposition S2.1 of the supplementary material bounds the tail `∑_{n ≥ P} |c_n(E)|` of the
Chebyshev series of `δ_ε(E - x/s)` by

  `(2s/π) [2 / (cosh y √((1-a)(3+a))) + (√(π/2)/(sε)) e^{-(1-a)²/(8s²ε²)}]`
  `× 1/(1 - e^{-y}) × exp(sinh² y / (2s²ε²) - P²s²ε²)`,   `y = P s² ε²`, `a = |sE|`.

`tail_simplify` proves that, under the hypotheses `a ≤ 1/2`, `P s ε ≥ 1` and `P² s³ ε³ ≤ 1` of
Lemma 2.6, this expression is at most `20 / (π P s ε²) · e^{-P² s² ε² / 2}`.
Proposition S2.1 itself (the shift of the contour) is proved in `DosProofs.ChebyshevTail`.
-/

namespace DosProofs

open Real

/-- `sinh y ≤ y + y³/5` on `[0, 1]`. -/
theorem sinh_le_cubic {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : sinh y ≤ y + y ^ 3 / 5 := by
  have hb1 := Real.exp_bound (x := y) (by rw [abs_of_nonneg h0]; exact h1) (n := 5) (by norm_num)
  have hb2 := Real.exp_bound (x := -y) (by rw [abs_neg, abs_of_nonneg h0]; exact h1) (n := 5)
    (by norm_num)
  rw [abs_le] at hb1 hb2
  rw [abs_neg] at hb2
  rw [abs_of_nonneg h0] at hb1 hb2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb1 hb2
  norm_num at hb1 hb2
  have h5 : y ^ 5 ≤ y ^ 3 := pow_le_pow_of_le_one h0 h1 (by norm_num)
  have h3 : 0 ≤ y ^ 3 := pow_nonneg h0 3
  rw [Real.sinh_eq]
  linarith [hb1.2, hb2.1]

/-- The exponent of the tail bound: `sinh² y ≤ y² (1 + 0.44 y²)` on `[0, 1]`. -/
theorem sinh_sq_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    sinh y ^ 2 ≤ y ^ 2 + 0.44 * y ^ 4 := by
  have hs := sinh_le_cubic h0 h1
  have hs0 : 0 ≤ sinh y := Real.sinh_nonneg_iff.mpr h0
  have h2 : y ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have hsq : sinh y ^ 2 ≤ (y + y ^ 3 / 5) ^ 2 := pow_le_pow_left₀ hs0 hs 2
  have h4 : 0 ≤ y ^ 4 := pow_nonneg h0 4
  have h6 : y ^ 6 ≤ y ^ 4 := pow_le_pow_of_le_one h0 h1 (by norm_num)
  nlinarith [hsq, h4, h6]

/-- `u e^{-u²/2} ≤ e^{-1/2}` for all real `u`. -/
theorem mul_exp_neg_sq_le (u : ℝ) : u * exp (-(u ^ 2 / 2)) ≤ exp (-(1 / 2)) := by
  have h1 : u ≤ exp ((u ^ 2 - 1) / 2) := by
    have := Real.add_one_le_exp ((u ^ 2 - 1) / 2)
    nlinarith [sq_nonneg (u - 1)]
  calc u * exp (-(u ^ 2 / 2)) ≤ exp ((u ^ 2 - 1) / 2) * exp (-(u ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = exp (-(1 / 2)) := by rw [← exp_add]; congr 1; ring

theorem exp_half_lower : (1.6486 : ℝ) < exp (1 / 2) := by
  have h : exp (1 / 2) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
  have he := Real.exp_one_gt_d9
  by_contra hcon
  push Not at hcon
  have : exp (1 / 2) ^ 2 ≤ 1.6486 ^ 2 := pow_le_pow_left₀ (exp_pos _).le hcon 2
  rw [h] at this
  norm_num at this
  linarith

theorem exp_half_upper : exp (1 / 2) < (1.6488 : ℝ) := by
  have h : exp (1 / 2) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
  have he := Real.exp_one_lt_d9
  by_contra hcon
  push Not at hcon
  have : (1.6488 : ℝ) ^ 2 ≤ exp (1 / 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hcon 2
  rw [h] at this
  norm_num at this
  linarith

theorem exp_neg_half_upper : exp (-(1 / 2)) < (0.6066 : ℝ) := by
  rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
  have := exp_half_lower
  norm_num at this ⊢
  linarith

theorem sqrt_pi_half_le : √(π / 2) ≤ 1.255 := by
  rw [Real.sqrt_le_left (by norm_num)]
  have := Real.pi_lt_d2
  norm_num
  linarith

/-- The second term of the bracket: `(√(π/2)/x) e^{-b/(8x²)} ≤ 3.05` for `x > 0`, `b ≥ 1/4`. -/
theorem bracket_second {x b : ℝ} (hx : 0 < x) (hb : 1 / 4 ≤ b) :
    √(π / 2) / x * exp (-(b / (8 * x ^ 2))) ≤ 3.05 := by
  have hx2 : 0 < x ^ 2 := pow_pos hx 2
  have h1 : exp (-(b / (8 * x ^ 2))) ≤ exp (-((1 / (4 * x)) ^ 2 / 2)) := by
    apply exp_le_exp.mpr
    have : (1 / (4 * x)) ^ 2 / 2 = (1 / 4) / (8 * x ^ 2) := by field_simp; ring
    rw [this]
    apply neg_le_neg
    gcongr
  have h2 := mul_exp_neg_sq_le (1 / (4 * x))
  have h3 := sqrt_pi_half_le
  have h4 := exp_neg_half_upper
  have hsq : 0 ≤ √(π / 2) := Real.sqrt_nonneg _
  calc √(π / 2) / x * exp (-(b / (8 * x ^ 2)))
      ≤ √(π / 2) / x * exp (-((1 / (4 * x)) ^ 2 / 2)) := by gcongr
    _ = 4 * √(π / 2) * (1 / (4 * x) * exp (-((1 / (4 * x)) ^ 2 / 2))) := by field_simp
    _ ≤ 4 * √(π / 2) * exp (-(1 / 2)) := by gcongr
    _ ≤ 4 * 1.255 * 0.6066 := by gcongr
    _ ≤ 3.05 := by norm_num

/-- The first term of the bracket: `2 / (cosh y √((1-a)(3+a))) ≤ 1.52` for `0 ≤ a ≤ 1/2`. -/
theorem bracket_first {a : ℝ} (y : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) :
    2 / (cosh y * √((1 - a) * (3 + a))) ≤ 1.52 := by
  have h1 : (1.32 : ℝ) ≤ √((1 - a) * (3 + a)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have h2 := Real.one_le_cosh y
  have h3 : (1.32 : ℝ) ≤ cosh y * √((1 - a) * (3 + a)) := by nlinarith
  calc 2 / (cosh y * √((1 - a) * (3 + a))) ≤ 2 / 1.32 := by gcongr
    _ ≤ 1.52 := by norm_num

/-- The geometric factor: `1 / (1 - e^{-y}) ≤ e^{1/2} / y` for `0 < y ≤ 1`. -/
theorem geometric_factor {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) :
    1 / (1 - exp (-y)) ≤ exp (1 / 2) / y := by
  have hs : y / 2 ≤ sinh (y / 2) := Real.self_le_sinh_iff.mpr (by linarith)
  rw [Real.sinh_eq] at hs
  have hE : exp (-y) = exp (-(y / 2)) * exp (-(y / 2)) := by rw [← exp_add]; congr 1; ring
  have hone : exp (y / 2) * exp (-(y / 2)) = 1 := by rw [← exp_add]; simp
  have hpos : 0 < exp (-(y / 2)) := exp_pos _
  -- 1 - e^{-y} = e^{-y/2} (e^{y/2} - e^{-y/2}) ≥ y e^{-y/2} ≥ y e^{-1/2}
  have hlow : y * exp (-(1 / 2)) ≤ 1 - exp (-y) := by
    have hmono : exp (-(1 / 2)) ≤ exp (-(y / 2)) := exp_le_exp.mpr (by linarith)
    have h2 : y * exp (-(y / 2)) ≤ 1 - exp (-y) := by
      rw [hE]
      have : (exp (y / 2) - exp (-(y / 2))) * exp (-(y / 2)) = 1 - exp (-(y / 2)) * exp (-(y / 2)) := by
        rw [sub_mul, hone]
      rw [← this]
      apply mul_le_mul_of_nonneg_right _ hpos.le
      linarith
    calc y * exp (-(1 / 2)) ≤ y * exp (-(y / 2)) := by gcongr
      _ ≤ _ := h2
  have hpos2 : 0 < y * exp (-(1 / 2)) := mul_pos h0 (exp_pos _)
  calc 1 / (1 - exp (-y)) ≤ 1 / (y * exp (-(1 / 2))) := by gcongr
    _ = exp (1 / 2) / y := by rw [exp_neg]; field_simp

/-- **Lemma 2.6, second inequality, given Proposition S2.1.** Here `a = |sE|` and `P` is the
number of moments (as a real number). -/
theorem tail_simplify (s ε a P : ℝ) (hs : 0 < s) (hε : 0 < ε) (hP : 0 < P) (ha0 : 0 ≤ a)
    (ha : a ≤ 1 / 2) (hP1 : 1 ≤ P * s * ε) (hP2 : P ^ 2 * s ^ 3 * ε ^ 3 ≤ 1) :
    2 * s / π * (2 / (cosh (P * s ^ 2 * ε ^ 2) * √((1 - a) * (3 + a)))
        + √(π / 2) / (s * ε) * exp (-((1 - a) ^ 2 / (8 * s ^ 2 * ε ^ 2))))
      * (1 / (1 - exp (-(P * s ^ 2 * ε ^ 2))))
      * exp (sinh (P * s ^ 2 * ε ^ 2) ^ 2 / (2 * s ^ 2 * ε ^ 2) - P ^ 2 * s ^ 2 * ε ^ 2)
    ≤ 20 / (π * P * s * ε ^ 2) * exp (-(P ^ 2 * s ^ 2 * ε ^ 2 / 2)) := by
  set x := s * ε with hx
  have hx0 : 0 < x := mul_pos hs hε
  set y := P * s ^ 2 * ε ^ 2 with hy
  have hyx : y = P * x ^ 2 := by rw [hy, hx]; ring
  have hy0 : 0 < y := by rw [hyx]; positivity
  have hy1 : y ≤ 1 := by
    -- y = P² x³ / (P x) ≤ 1
    have h1 : 1 ≤ P * x := by rw [hx]; linarith [hP1, show P * (s * ε) = P * s * ε by ring]
    have h2 : P ^ 2 * x ^ 3 ≤ 1 := by rw [hx]; linarith [hP2, show P ^ 2 * (s * ε) ^ 3 = P ^ 2 * s ^ 3 * ε ^ 3 by ring]
    have h3 : y * (P * x) = P ^ 2 * x ^ 3 := by rw [hyx]; ring
    nlinarith
  have hπ : 0 < π := Real.pi_pos
  -- the bracket
  have hB1 := bracket_first y ha0 ha
  have hb : 1 / 4 ≤ (1 - a) ^ 2 := by nlinarith
  have hB2 := bracket_second hx0 hb
  have h8 : 8 * s ^ 2 * ε ^ 2 = 8 * x ^ 2 := by rw [hx]; ring
  rw [h8]
  have hB : 2 / (cosh y * √((1 - a) * (3 + a)))
      + √(π / 2) / x * exp (-((1 - a) ^ 2 / (8 * x ^ 2))) ≤ 4.57 := by linarith
  have hB0 : 0 ≤ 2 / (cosh y * √((1 - a) * (3 + a)))
      + √(π / 2) / x * exp (-((1 - a) ^ 2 / (8 * x ^ 2))) := by
    have := Real.one_le_cosh y
    positivity
  -- the geometric factor
  have hG := geometric_factor hy0 hy1
  have hG0 : 0 ≤ 1 / (1 - exp (-y)) := by
    have : exp (-y) < 1 := by
      have h := exp_lt_exp.mpr (show -y < 0 by linarith)
      rwa [exp_zero] at h
    have : 0 < 1 - exp (-y) := by linarith
    positivity
  -- the exponent
  have h2x : 2 * s ^ 2 * ε ^ 2 = 2 * x ^ 2 := by rw [hx]; ring
  have hPx : P ^ 2 * s ^ 2 * ε ^ 2 = P ^ 2 * x ^ 2 := by rw [hx]; ring
  rw [h2x, hPx]
  have hx2 : 0 < x ^ 2 := pow_pos hx0 2
  have hexp : sinh y ^ 2 / (2 * x ^ 2) - P ^ 2 * x ^ 2 ≤ -(P ^ 2 * x ^ 2 / 2) + 0.22 := by
    have hsq := sinh_sq_le hy0.le hy1
    have h1 : sinh y ^ 2 / (2 * x ^ 2) ≤ (y ^ 2 + 0.44 * y ^ 4) / (2 * x ^ 2) := by gcongr
    have h2 : (y ^ 2 + 0.44 * y ^ 4) / (2 * x ^ 2) = P ^ 2 * x ^ 2 / 2 + 0.22 * (P ^ 2 * x ^ 3) ^ 2 := by
      rw [hyx]; field_simp; ring
    have h3 : P ^ 2 * x ^ 3 ≤ 1 := by
      rw [hx]; linarith [hP2, show P ^ 2 * (s * ε) ^ 3 = P ^ 2 * s ^ 3 * ε ^ 3 by ring]
    have h4 : (P ^ 2 * x ^ 3) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h3
    linarith
  have hE : exp (sinh y ^ 2 / (2 * x ^ 2) - P ^ 2 * x ^ 2)
      ≤ exp 0.22 * exp (-(P ^ 2 * x ^ 2 / 2)) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    linarith
  have h022 : exp 0.22 ≤ 1.2821 := by
    have h := Real.add_one_le_exp (-0.22)
    have hinv : exp 0.22 = (exp (-0.22))⁻¹ := by rw [← exp_neg]; norm_num
    rw [hinv]
    have hpos : (0 : ℝ) < 0.78 := by norm_num
    calc (exp (-0.22))⁻¹ ≤ (0.78 : ℝ)⁻¹ := by
          apply inv_anti₀ hpos; linarith
      _ ≤ 1.2821 := by norm_num
  have hhalf := exp_half_upper
  have hEpos : 0 < exp (-(P ^ 2 * x ^ 2 / 2)) := exp_pos _
  -- assemble
  calc 2 * s / π * (2 / (cosh y * √((1 - a) * (3 + a)))
          + √(π / 2) / x * exp (-((1 - a) ^ 2 / (8 * x ^ 2))))
        * (1 / (1 - exp (-y)))
        * exp (sinh y ^ 2 / (2 * x ^ 2) - P ^ 2 * x ^ 2)
      ≤ 2 * s / π * 4.57 * (exp (1 / 2) / y) * (exp 0.22 * exp (-(P ^ 2 * x ^ 2 / 2))) := by
        gcongr
    _ ≤ 2 * s / π * 4.57 * (1.6488 / y) * (1.2821 * exp (-(P ^ 2 * x ^ 2 / 2))) := by
        gcongr
    _ = (2 * 4.57 * 1.6488 * 1.2821) / (π * P * s * ε ^ 2) * exp (-(P ^ 2 * x ^ 2 / 2)) := by
        rw [hy]; field_simp
    _ ≤ 20 / (π * P * s * ε ^ 2) * exp (-(P ^ 2 * x ^ 2 / 2)) := by
        gcongr
        norm_num

end DosProofs
