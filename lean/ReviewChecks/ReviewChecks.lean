/-
Elementary statements used in the evaluation of an outside review of the manuscript
(1 December 2026). Lean 4.35.0, Mathlib v4.35.0.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-- Appendix A, A–B shells: over nonnegative integer pairs the printed rule never takes the
value 4 (the second A–B shell, squared radius 4 a²/3). -/
theorem shell_rule_nonneg_ne_four (m₁ m₂ : ℕ) :
    3 * (m₁ ^ 2 + m₁ * m₂ + m₂ ^ 2) + 3 * (m₁ + m₂) + 1 ≠ 4 := by
  intro h
  rcases Nat.eq_zero_or_pos m₁ with h1 | h1
  · rcases Nat.eq_zero_or_pos m₂ with h2 | h2
    · subst h1; subst h2; simp at h
    · subst h1
      have : m₂ ^ 2 ≥ 1 := Nat.one_le_pow _ _ h2
      nlinarith
  · have : m₁ ^ 2 ≥ 1 := Nat.one_le_pow _ _ h1
    nlinarith [Nat.zero_le (m₁ * m₂), Nat.zero_le (m₂ ^ 2)]

/-- The value 4 is attained on the full coset, at m = (-1, -1). -/
theorem shell_rule_int_four :
    3 * ((-1 : ℤ) ^ 2 + (-1) * (-1) + (-1) ^ 2) + 3 * ((-1) + (-1)) + 1 = 4 := by norm_num

/-- Brillouin-zone grid with N = 4. For the node B m/4 and the point B(2/3,1/3) + B n of the
K valley, the difference is B(a,b)/12 with a = 3 m₁ - 8 - 12 n₁ and b = 3 m₂ - 4 - 12 n₂, so
a ≡ 1 and b ≡ 2 (mod 3); the hexagonal form a² - a b + b² is then at least 3, that is, the
squared distance 3|K|²(a² - a b + b²)/144 is at least |K|²/16. -/
theorem grid4_form_ge_three (a b : ℤ) (ha : a % 3 = 1) (hb : b % 3 = 2) :
    a ^ 2 - a * b + b ^ 2 ≥ 3 := by
  by_contra hlt
  push Not at hlt
  have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 ≤ 8 := by nlinarith
  have hb2 : b ^ 2 ≤ 2 := by nlinarith [sq_nonneg (2 * a - b)]
  have hb1 : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith
  have ha2 : (2 * a - b) ^ 2 ≤ 8 := by nlinarith [sq_nonneg b]
  have ha1 : -2 ≤ 2 * a - b ∧ 2 * a - b ≤ 2 := by constructor <;> nlinarith
  obtain ⟨hb_lo, hb_hi⟩ := hb1
  obtain ⟨ha_lo, ha_hi⟩ := ha1
  have : a ≤ 1 ∧ -1 ≤ a := by constructor <;> omega
  obtain ⟨hau, hal⟩ := this
  interval_cases a <;> interval_cases b <;> omega

/-- The same for the K' valley, B(1/3,2/3) + B n: a ≡ 2 and b ≡ 1 (mod 3). -/
theorem grid4_form_ge_three' (a b : ℤ) (ha : a % 3 = 2) (hb : b % 3 = 1) :
    a ^ 2 - a * b + b ^ 2 ≥ 3 := by
  have := grid4_form_ge_three b a hb ha
  nlinarith

/-- The bound is attained: the node m = (3,1) with n = 0 gives (a,b) = (1,-1). -/
theorem grid4_form_attained : ((1 : ℤ)) ^ 2 - 1 * (-1) + (-1) ^ 2 = 3 := by norm_num

/-- Printed grid (2.46): (N-1)² nodes of weight 1/N² give the mass (N-1)²/N² < 1 to the
constant function 1. -/
theorem printed_grid_mass (N : ℕ) (hN : 1 ≤ N) :
    ((N : ℝ) - 1) ^ 2 / (N : ℝ) ^ 2 < 1 := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [div_lt_one (by positivity)]
  nlinarith

/-- Scalar test of the τ lemma: for δ_ε(x) = e^{-x²/(2ε²)}/(ε c) with any normalising constant c
(c = √(2π) in the manuscript), δ_ε(0) - δ_ε(ε) = (1 - e^{-1/2}) / (ε c). -/
theorem gaussian_shift (ε c : ℝ) (hε : 0 < ε) :
    1 / (ε * c) * Real.exp (-(0 : ℝ) ^ 2 / (2 * ε ^ 2))
      - 1 / (ε * c) * Real.exp (-ε ^ 2 / (2 * ε ^ 2))
      = (1 - Real.exp (-(1 / 2 : ℝ))) / (ε * c) := by
  have h1 : -ε ^ 2 / (2 * ε ^ 2) = -(1 / 2 : ℝ) := by field_simp
  rw [h1]
  simp
  ring

/-- Combes–Thomas choice in the L estimate: with γ = log(1 + η/(2M))/b the Schur bound
M (e^{γ b} - 1) equals η/2. -/
theorem combes_thomas_rate (M η b : ℝ) (hM : 0 < M) (hη : 0 < η) (hb : 0 < b) :
    M * (Real.exp (Real.log (1 + η / (2 * M)) / b * b) - 1) = η / 2 := by
  have hpos : 0 < 1 + η / (2 * M) := by positivity
  rw [div_mul_cancel₀ _ hb.ne', Real.exp_log hpos]
  field_simp
  ring

/-- Normalisation test of Lemma 2.1: one orbital of unit amplitude out of two per label. -/
theorem erg_average_test : ((1 : ℝ) + 0) / 2 ≠ 1 := by norm_num

#print axioms shell_rule_nonneg_ne_four
#print axioms shell_rule_int_four
#print axioms grid4_form_ge_three
#print axioms grid4_form_ge_three'
#print axioms printed_grid_mass
#print axioms gaussian_shift
#print axioms combes_thomas_rate
#print axioms erg_average_test
