import Mathlib.Analysis.Fourier.AddCircle
import DosProofs.ChebyshevTail

/-!
# The Chebyshev series of the Gaussian converges to the Gaussian

For `|sE| < 1`, `δ_ε(E - cos θ / s) = ∑_n c_n(E) cos(nθ)` for every real `θ`
(`hasSum_chebCoeff_cos`). This is the statement "this function is `f_E`" in the proof of
Lemma 2.6: the coefficients are summable by Proposition S2.1, and a continuous periodic function
with summable Fourier coefficients is the sum of its Fourier series.
-/

namespace DosProofs

open Complex MeasureTheory

/-- `J_n = ∫_0^π δ_ε(E - cos θ / s) cos(nθ) dθ`. -/
noncomputable def chebInt (ε s E : ℝ) (n : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, gauss ε (E - Real.cos θ / s) * Real.cos (n * θ)

theorem chebCoeff_eq_chebInt (ε s E : ℝ) (n : ℕ) :
    chebCoeff ε s E n = (if n = 0 then 1 else 2) / Real.pi * chebInt ε s E n := rfl

/-- `θ ↦ δ_ε(E - cos θ / s)` as a complex function. -/
noncomputable def gaussCos (ε s E : ℝ) (θ : ℝ) : ℂ := ((gauss ε (E - Real.cos θ / s) : ℝ) : ℂ)

theorem gaussCos_periodic (ε s E : ℝ) : Function.Periodic (gaussCos ε s E) (2 * Real.pi) := by
  intro θ
  simp only [gaussCos, Real.cos_add_two_pi]

theorem continuous_gaussCos (ε s E : ℝ) : Continuous (gaussCos ε s E) := by
  unfold gaussCos gauss
  fun_prop

theorem gaussCos_mul_exp (ε s E : ℝ) (n : ℕ) (θ : ℝ) :
    gaussCos ε s E θ * cexp (-(I * n * θ)) = chebIntegrand ε s E n (θ : ℂ) := by
  rw [chebIntegrand, ← Complex.ofReal_cos, gaussC_ofReal, gaussCos]

theorem gaussCos_neg (ε s E θ : ℝ) : gaussCos ε s E (-θ) = gaussCos ε s E θ := by
  simp only [gaussCos, Real.cos_neg]

local instance factTwoPi : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `θ ↦ δ_ε(E - cos θ / s)` as a continuous function on the circle `ℝ / 2πℤ`. -/
noncomputable def gaussCircle (ε s E : ℝ) : C(AddCircle (2 * Real.pi), ℂ) :=
  ⟨(gaussCos_periodic ε s E).lift, continuous_coinduced_dom.mpr (continuous_gaussCos ε s E)⟩

theorem gaussCircle_coe (ε s E θ : ℝ) :
    gaussCircle ε s E (θ : AddCircle (2 * Real.pi)) = gaussCos ε s E θ := rfl

/-- The Fourier coefficients of `θ ↦ δ_ε(E - cos θ / s)` are `J_{|k|} / π`. -/
theorem fourierCoeff_gaussCircle (ε s E : ℝ) (k : ℤ) :
    fourierCoeff (gaussCircle ε s E) k = ((chebInt ε s E k.natAbs / Real.pi : ℝ) : ℂ) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h1 : fourierCoeff (gaussCircle ε s E) k
      = ((1 / (2 * Real.pi) : ℝ) : ℂ)
        * ∫ θ in (-Real.pi)..Real.pi, gaussCos ε s E θ * cexp (-(I * k * θ)) := by
    rw [fourierCoeff_eq_intervalIntegral _ k (-Real.pi), Complex.real_smul]
    have : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [this]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [fourier_coe_apply, smul_eq_mul, gaussCircle_coe]
    rw [mul_comm]
    congr 2
    push_cast
    field_simp
  have h2 : ∫ θ in (-Real.pi)..Real.pi, gaussCos ε s E θ * cexp (-(I * k * θ))
      = ∫ θ in (-Real.pi)..Real.pi, chebIntegrand ε s E k.natAbs (θ : ℂ) := by
    rcases Int.natAbs_eq k with hk | hk
    · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [← gaussCos_mul_exp]
      congr 3
      conv_lhs => rw [hk]
      simp
    · have hsub := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
        (fun θ : ℝ ↦ gaussCos ε s E θ * cexp (-(I * k * θ)))
      rw [neg_neg] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hk' : ((k.natAbs : ℕ) : ℂ) = -(k : ℂ) := by
        have h := congrArg (fun z : ℤ ↦ (z : ℂ)) hk
        simp only [Int.cast_neg, Int.cast_natCast] at h
        linear_combination h
      rw [← gaussCos_mul_exp, gaussCos_neg]
      congr 2
      rw [hk', Complex.ofReal_neg]
      ring
  rw [h1, h2, integral_chebIntegrand_eq, chebInt]
  push_cast
  field_simp

theorem abs_chebInt_div_pi_le (ε s E : ℝ) (n : ℕ) :
    |chebInt ε s E n / Real.pi| ≤ |chebCoeff ε s E n| := by
  rw [chebCoeff_eq_chebInt]
  have hπ := Real.pi_pos
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte]
    rw [div_mul_eq_mul_div, one_mul]
  · simp only [hn, ↓reduceIte]
    rw [div_mul_eq_mul_div, mul_div_assoc, abs_mul, abs_two]
    linarith [abs_nonneg (chebInt ε s E n / Real.pi)]

theorem summable_abs_chebCoeff {ε s E : ℝ} (hε : 0 < ε) (hs : 0 < s) (hE : |s * E| < 1) :
    Summable fun n : ℕ ↦ |chebCoeff ε s E n| :=
  (summable_nat_add_iff 1).mp (chebCoeff_tail_le hε hs hE le_rfl).1

theorem summable_fourierCoeff_gaussCircle_of_summable {ε s E : ℝ}
    (hc : Summable fun n : ℕ ↦ |chebCoeff ε s E n|) :
    Summable (fourierCoeff (gaussCircle ε s E)) := by
  have hnat : Summable fun n : ℕ ↦ |chebInt ε s E n / Real.pi| :=
    Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) (abs_chebInt_div_pi_le ε s E) hc
  refine Summable.of_norm ?_
  have hnorm : ∀ k : ℤ, ‖fourierCoeff (gaussCircle ε s E) k‖ = |chebInt ε s E k.natAbs / Real.pi| := by
    intro k
    rw [fourierCoeff_gaussCircle, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [hnorm]
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using hnat
  · simpa using hnat

theorem summable_fourierCoeff_gaussCircle {ε s E : ℝ} (hε : 0 < ε) (hs : 0 < s)
    (hE : |s * E| < 1) : Summable (fourierCoeff (gaussCircle ε s E)) :=
  summable_fourierCoeff_gaussCircle_of_summable (summable_abs_chebCoeff hε hs hE)

/-- **The Chebyshev series of the Gaussian**, if the coefficients are absolutely summable: for
every real `θ`, `δ_ε(E - cos θ / s) = ∑_n c_n(E) cos(nθ)`. -/
theorem hasSum_chebCoeff_cos_of_summable {ε s E : ℝ}
    (hc : Summable fun n : ℕ ↦ |chebCoeff ε s E n|) (θ : ℝ) :
    HasSum (fun n : ℕ ↦ chebCoeff ε s E n * Real.cos (n * θ)) (gauss ε (E - Real.cos θ / s)) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hZ := has_pointwise_sum_fourier_series_of_summable
    (summable_fourierCoeff_gaussCircle_of_summable hc) (θ : AddCircle (2 * Real.pi))
  have hN := hZ.nat_add_neg
  rw [gaussCircle_coe] at hN
  have hterm : ∀ n : ℕ,
      fourierCoeff (gaussCircle ε s E) (n : ℤ) • fourier (n : ℤ) (θ : AddCircle (2 * Real.pi))
        + fourierCoeff (gaussCircle ε s E) (-(n : ℤ)) • fourier (-(n : ℤ)) (θ : AddCircle (2 * Real.pi))
      = ((2 * chebInt ε s E n / Real.pi * Real.cos (n * θ) : ℝ) : ℂ) := by
    intro n
    rw [fourierCoeff_gaussCircle, fourierCoeff_gaussCircle, Int.natAbs_neg, Int.natAbs_natCast,
      fourier_coe_apply, fourier_coe_apply, smul_eq_mul, smul_eq_mul, ← mul_add]
    have hcos : cexp (2 * Real.pi * I * ((n : ℤ) : ℂ) * θ / (2 * Real.pi : ℝ))
        + cexp (2 * Real.pi * I * ((-(n : ℤ) : ℤ) : ℂ) * θ / (2 * Real.pi : ℝ))
        = 2 * ((Real.cos (n * θ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.two_cos]
      congr 2
      · push_cast; field_simp
      · push_cast; field_simp
    rw [hcos]
    push_cast
    ring
  simp_rw [hterm] at hN
  have h0 : fourierCoeff (gaussCircle ε s E) 0 • fourier 0 (θ : AddCircle (2 * Real.pi))
      = ((chebInt ε s E 0 / Real.pi : ℝ) : ℂ) := by
    rw [fourierCoeff_gaussCircle, fourier_zero, smul_eq_mul, mul_one, Int.natAbs_zero]
  rw [h0] at hN
  have hite : HasSum (fun n : ℕ ↦ if n = 0 then ((chebInt ε s E 0 / Real.pi : ℝ) : ℂ) else 0)
      ((chebInt ε s E 0 / Real.pi : ℝ) : ℂ) := hasSum_ite_eq 0 _
  have hsub := hN.sub hite
  rw [add_sub_cancel_right] at hsub
  rw [← Complex.hasSum_ofReal]
  have hfun : (fun n : ℕ ↦ ((2 * chebInt ε s E n / Real.pi * Real.cos (n * θ) : ℝ) : ℂ)
        - if n = 0 then ((chebInt ε s E 0 / Real.pi : ℝ) : ℂ) else 0)
      = fun n : ℕ ↦ ((chebCoeff ε s E n * Real.cos (n * θ) : ℝ) : ℂ) := by
    funext n
    rw [chebCoeff_eq_chebInt]
    by_cases hn : n = 0
    · subst hn
      simp only [↓reduceIte, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
      push_cast
      ring
    · simp only [hn, ↓reduceIte, sub_zero]
      push_cast
      ring
  rw [hfun] at hsub
  exact hsub

/-- **The Chebyshev series of the Gaussian.** For `|sE| < 1` and every real `θ`,
`δ_ε(E - cos θ / s) = ∑_n c_n(E) cos(nθ)`. -/
theorem hasSum_chebCoeff_cos {ε s E : ℝ} (hε : 0 < ε) (hs : 0 < s) (hE : |s * E| < 1) (θ : ℝ) :
    HasSum (fun n : ℕ ↦ chebCoeff ε s E n * Real.cos (n * θ)) (gauss ε (E - Real.cos θ / s)) :=
  hasSum_chebCoeff_cos_of_summable (summable_abs_chebCoeff hε hs hE) θ

end DosProofs
