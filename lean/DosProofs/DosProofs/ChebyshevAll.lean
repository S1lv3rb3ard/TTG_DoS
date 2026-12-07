import DosProofs.ChebyshevApprox
import DosProofs.ChebyshevBound

/-!
# Chebyshev coefficients of the Gaussian, uniformly in the energy

The bounds of `DosProofs.ChebyshevTail` assume `|sE| < 1`. Here `E` is arbitrary.

* `abs_chebCoeff_le_all`: `|c_n(E)| ≤ 2 e^{sinh²y/(2s²ε²)} (ε√(2π))⁻¹ e^{-ny}` for all `E`, `y`.
* `chebCoeff_tail_le_exp`: for `sε ≤ 1` and `P ≥ 1`,
  `∑_{n ≥ P} |c_n(E)| ≤ 6 (s ε²)⁻¹ e^{-P s ε / 2}` for all `E`.
* `norm_gauss_sub_chebyshev_le_exp`: the corresponding approximation of `δ_ε(E - a)`.
-/

namespace DosProofs

open Complex Polynomial Finset

theorem ellipseWeight_le_one (ε s E y θ : ℝ) : ellipseWeight ε s E y θ ≤ 1 := by
  unfold ellipseWeight
  rw [Real.exp_le_one_iff, neg_div]
  have : 0 ≤ (Real.cos θ * Real.cosh y - s * E) ^ 2 / (2 * s ^ 2 * ε ^ 2) := by positivity
  linarith

theorem abs_chebCoeff_le_all {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) (E : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (y : ℝ) :
    |chebCoeff ε s E n|
      ≤ 2 * (Real.exp (Real.sinh y ^ 2 / (2 * s ^ 2 * ε ^ 2)) / (ε * √(2 * Real.pi)))
        * Real.exp (-(n * y)) := by
  have hπ := Real.pi_pos
  have h1 := chebCoeff_eq_integral ε s E hn
  rw [integral_chebIntegrand_shift ε s E n y] at h1
  set K : ℝ := Real.exp (Real.sinh y ^ 2 / (2 * s ^ 2 * ε ^ 2)) / (ε * √(2 * Real.pi)) with hK
  have hK0 : 0 ≤ K := by positivity
  have h2 : ‖∫ θ in (-Real.pi)..Real.pi, chebIntegrand ε s E n ((θ : ℂ) - y * I)‖
      ≤ K * Real.exp (-(n * y)) * |Real.pi - -Real.pi| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
    refine (norm_chebIntegrand_shift_le hε hs E n y θ).trans ?_
    exact mul_le_of_le_one_right (by positivity) (ellipseWeight_le_one ε s E y θ)
  have h3 : |chebCoeff ε s E n| = ‖((chebCoeff ε s E n : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [h3, h1, norm_mul]
  have h4 : ‖(1 / Real.pi : ℂ)‖ = 1 / Real.pi := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hπ.le]
  have h5 : |Real.pi - -Real.pi| = 2 * Real.pi := by
    rw [abs_of_nonneg (by linarith)]; ring
  rw [h4]
  rw [h5] at h2
  calc 1 / Real.pi * ‖∫ θ in (-Real.pi)..Real.pi, chebIntegrand ε s E n ((θ : ℂ) - y * I)‖
      ≤ 1 / Real.pi * (K * Real.exp (-(n * y)) * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * K * Real.exp (-(n * y)) := by field_simp

theorem chebCoeff_tail_le_all {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) (E : ℝ) {P : ℕ} (hP : 1 ≤ P)
    {y : ℝ} (hy : 0 < y) :
    Summable (fun n : ℕ ↦ |chebCoeff ε s E (n + P)|) ∧
      ∑' n : ℕ, |chebCoeff ε s E (n + P)|
        ≤ 2 * (Real.exp (Real.sinh y ^ 2 / (2 * s ^ 2 * ε ^ 2)) / (ε * √(2 * Real.pi)))
          * Real.exp (-(P * y)) / (1 - Real.exp (-y)) := by
  set K : ℝ := 2 * (Real.exp (Real.sinh y ^ 2 / (2 * s ^ 2 * ε ^ 2)) / (ε * √(2 * Real.pi)))
    with hK
  have hK0 : 0 ≤ K := by positivity
  have hr0 : 0 ≤ Real.exp (-y) := (Real.exp_pos _).le
  have hr1 : Real.exp (-y) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hgeo := hasSum_geometric_of_lt_one hr0 hr1
  have hle : ∀ n : ℕ, |chebCoeff ε s E (n + P)|
      ≤ K * Real.exp (-(P * y)) * Real.exp (-y) ^ n := by
    intro n
    refine (abs_chebCoeff_le_all hε hs E (by omega : 1 ≤ n + P) y).trans (le_of_eq ?_)
    have he : Real.exp (-(((n + P : ℕ) : ℝ) * y)) = Real.exp (-(P * y)) * Real.exp (-y) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [he, hK]
    ring
  have hsum : Summable fun n : ℕ ↦ K * Real.exp (-(P * y)) * Real.exp (-y) ^ n :=
    hgeo.summable.mul_left _
  have hs1 : Summable fun n : ℕ ↦ |chebCoeff ε s E (n + P)| :=
    Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) hle hsum
  refine ⟨hs1, (hs1.tsum_le_tsum hle hsum).trans (le_of_eq ?_)⟩
  rw [tsum_mul_left, hgeo.tsum_eq]
  ring

theorem summable_abs_chebCoeff_all {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) (E : ℝ) :
    Summable fun n : ℕ ↦ |chebCoeff ε s E n| :=
  (summable_nat_add_iff 1).mp (chebCoeff_tail_le_all hε hs E le_rfl one_pos).1

/-- **The tail of the Chebyshev coefficients, uniformly in `E`.** For `sε ≤ 1` and `P ≥ 1`,
`∑_{n ≥ P} |c_n(E)| ≤ 6 (s ε²)⁻¹ e^{-P s ε / 2}`. -/
theorem chebCoeff_tail_le_exp {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) (hsε : s * ε ≤ 1) (E : ℝ)
    {P : ℕ} (hP : 1 ≤ P) :
    ∑' n : ℕ, |chebCoeff ε s E (n + P)| ≤ 6 / (s * ε ^ 2) * Real.exp (-(P * (s * ε) / 2)) := by
  have hx0 : 0 < s * ε := mul_pos hs hε
  set y : ℝ := s * ε / 2 with hy
  have hy0 : 0 < y := by positivity
  have hsinh : Real.sinh y ≤ s * ε := by
    have h2 := sinh_le_cubic (y := y) hy0.le (by linarith)
    have h3 : y ^ 3 ≤ y := by
      have : y ^ 2 ≤ 1 := by nlinarith
      nlinarith
    linarith
  have hsinh0 : 0 ≤ Real.sinh y := Real.sinh_nonneg_iff.mpr hy0.le
  obtain ⟨-, htail⟩ := chebCoeff_tail_le_all hε hs E hP hy0
  refine htail.trans ?_
  have hexp1 : Real.exp (Real.sinh y ^ 2 / (2 * s ^ 2 * ε ^ 2)) ≤ Real.exp (1 / 2) := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_iff₀ (by positivity)]
    have : Real.sinh y ^ 2 ≤ (s * ε) ^ 2 := pow_le_pow_left₀ hsinh0 hsinh 2
    nlinarith
  have hden : y / 2 ≤ 1 - Real.exp (-y) := by
    have h1 := Real.add_one_le_exp y
    have h2 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos (-y)
    have h4 : Real.exp (-y) ≤ 1 / (1 + y) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have h5 : 1 / (1 + y) ≤ 1 - y / 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hE : Real.exp (-(P * y)) = Real.exp (-(P * (s * ε) / 2)) := by
    rw [hy]; congr 1; ring
  have hsqrt : (2.5 : ℝ) ≤ √(2 * Real.pi) := by
    rw [show (2.5 : ℝ) = √(2.5 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_d2])
  have he := exp_half_upper
  have hsq0 : 0 < √(2 * Real.pi) := by linarith
  have hnum : 0 ≤ 2 * (Real.exp (1 / 2) / (ε * √(2 * Real.pi))) * Real.exp (-(P * y)) := by
    positivity
  have hstep : 2 * (Real.exp (Real.sinh y ^ 2 / (2 * s ^ 2 * ε ^ 2)) / (ε * √(2 * Real.pi)))
        * Real.exp (-(P * y))
      ≤ 2 * (Real.exp (1 / 2) / (ε * √(2 * Real.pi))) * Real.exp (-(P * y)) := by
    gcongr
  calc 2 * (Real.exp (Real.sinh y ^ 2 / (2 * s ^ 2 * ε ^ 2)) / (ε * √(2 * Real.pi)))
        * Real.exp (-(P * y)) / (1 - Real.exp (-y))
      ≤ 2 * (Real.exp (1 / 2) / (ε * √(2 * Real.pi))) * Real.exp (-(P * y))
        / (1 - Real.exp (-y)) :=
        div_le_div_of_nonneg_right hstep (by linarith)
    _ ≤ 2 * (Real.exp (1 / 2) / (ε * √(2 * Real.pi))) * Real.exp (-(P * y)) / (s * ε / 4) :=
        div_le_div_of_nonneg_left hnum (by positivity) (by rw [hy] at hden; linarith)
    _ = 8 * Real.exp (1 / 2) / √(2 * Real.pi) / (s * ε ^ 2) * Real.exp (-(P * y)) := by
        field_simp; ring
    _ ≤ 6 / (s * ε ^ 2) * Real.exp (-(P * (s * ε) / 2)) := by
        have h6 : 8 * Real.exp (1 / 2) / √(2 * Real.pi) ≤ 6 := by
          rw [div_le_iff₀ hsq0]
          nlinarith
        have h7 : 8 * Real.exp (1 / 2) / √(2 * Real.pi) / (s * ε ^ 2) ≤ 6 / (s * ε ^ 2) :=
          div_le_div_of_nonneg_right h6 (by positivity)
        rw [hE]
        exact mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le

section CStar

variable {A : Type*} [CStarAlgebra A]

/-- The Chebyshev approximation of `δ_ε(E - a)` for every `E`: for `sε ≤ 1`, `P ≥ 1` and
`σ(s a) ⊂ [-1, 1]`, `‖δ_ε(E - a) - ∑_{n<P} c_n(E) T_n(s a)‖ ≤ 6 (s ε²)⁻¹ e^{-P s ε / 2}`. -/
theorem norm_gauss_sub_chebyshev_le_exp {a : A} (ha : IsSelfAdjoint a) {ε s : ℝ} (hε : 0 < ε)
    (hs : 0 < s) (hsε : s * ε ≤ 1) (E : ℝ) (hspec : ∀ x ∈ spectrum ℝ a, |s * x| ≤ 1) {P : ℕ}
    (hP : 1 ≤ P) :
    ‖cfc (fun x : ℝ ↦ gauss ε (E - x)) a
        - ∑ n ∈ range P, chebCoeff ε s E n • aeval (s • a) (Chebyshev.T ℝ n)‖
      ≤ 6 / (s * ε ^ 2) * Real.exp (-(P * (s * ε) / 2)) :=
  (norm_gauss_sub_chebyshev_le_of_summable ha hs (summable_abs_chebCoeff_all hε hs E) hspec
    P).trans (chebCoeff_tail_le_exp hε hs hsε E hP)

end CStar

end DosProofs
