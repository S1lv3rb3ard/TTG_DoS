import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import DosProofs.ChebyshevSeries

/-!
# The Chebyshev approximation of `δ_ε(E - A)` (Lemma 2.6)

* `abs_gauss_sub_partial_le`: for `|s x| ≤ 1`,
  `|δ_ε(E - x) - ∑_{n<P} c_n(E) T_n(s x)| ≤ ∑_{n ≥ P} |c_n(E)|`.
* `norm_gauss_sub_chebyshev_le`: for a self-adjoint `a` of a unital C⋆-algebra with
  `σ(s a) ⊂ [-1, 1]`, `‖δ_ε(E - a) - ∑_{n<P} c_n(E) T_n(s a)‖ ≤ ∑_{n ≥ P} |c_n(E)|`.
* `errorP`: **Lemma 2.6**. On a Hilbert space, for `‖v‖ ≤ 1` and under `Psε ≥ 1`, `P²s³ε³ ≤ 1`,
  `|sE| ≤ 1/2`: `|⟨v, δ_ε(E - A) v⟩ - ⟨v, δ_ε^P(E, A) v⟩| ≤ ∑_{n ≥ P} |c_n(E)|
  ≤ 20/(π P s ε²) e^{-P²s²ε²/2}`.
-/

namespace DosProofs

open Polynomial Finset

theorem abs_gauss_sub_partial_le_of_summable {ε s E : ℝ} (hs : 0 < s)
    (hc : Summable fun n : ℕ ↦ |chebCoeff ε s E n|) (P : ℕ) {x : ℝ} (hx : |s * x| ≤ 1) :
    |gauss ε (E - x) - ∑ n ∈ range P, chebCoeff ε s E n * (Chebyshev.T ℝ n).eval (s * x)|
      ≤ ∑' n : ℕ, |chebCoeff ε s E (n + P)| := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  set θ := Real.arccos (s * x) with hθ
  have hcos : Real.cos θ = s * x := Real.cos_arccos h1 h2
  have hx' : Real.cos θ / s = x := by rw [hcos]; field_simp
  have hT : ∀ n : ℕ, (Chebyshev.T ℝ n).eval (s * x) = Real.cos (n * θ) := by
    intro n
    rw [← hcos, Chebyshev.T_real_cos]
    push_cast
    rfl
  have hsum := hasSum_chebCoeff_cos_of_summable hc θ
  rw [hx'] at hsum
  have hsplit := hsum.summable.sum_add_tsum_nat_add P
  rw [hsum.tsum_eq] at hsplit
  have hctail : Summable fun n : ℕ ↦ |chebCoeff ε s E (n + P)| := (summable_nat_add_iff P).mpr hc
  have hle : ∀ n : ℕ, ‖chebCoeff ε s E (n + P) * Real.cos ((n + P : ℕ) * θ)‖
      ≤ |chebCoeff ε s E (n + P)| := by
    intro n
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hnsum : Summable fun n : ℕ ↦ ‖chebCoeff ε s E (n + P) * Real.cos ((n + P : ℕ) * θ)‖ :=
    Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) hle hctail
  have hdiff : gauss ε (E - x) - ∑ n ∈ range P, chebCoeff ε s E n * (Chebyshev.T ℝ n).eval (s * x)
      = ∑' n : ℕ, chebCoeff ε s E (n + P) * Real.cos ((n + P : ℕ) * θ) := by
    rw [← hsplit]
    simp_rw [hT]
    ring
  rw [hdiff, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hnsum).trans (hnsum.tsum_le_tsum hle hctail)

theorem abs_gauss_sub_partial_le {ε s E : ℝ} (hε : 0 < ε) (hs : 0 < s) (hE : |s * E| < 1) (P : ℕ)
    {x : ℝ} (hx : |s * x| ≤ 1) :
    |gauss ε (E - x) - ∑ n ∈ range P, chebCoeff ε s E n * (Chebyshev.T ℝ n).eval (s * x)|
      ≤ ∑' n : ℕ, |chebCoeff ε s E (n + P)| :=
  abs_gauss_sub_partial_le_of_summable hs (summable_abs_chebCoeff hε hs hE) P hx

section CStar

variable {A : Type*} [CStarAlgebra A]

/-- `T_n(s a)` by the functional calculus is the polynomial `T_n` evaluated at `s a`. -/
theorem cfc_chebyshev_eq_aeval {a : A} (ha : IsSelfAdjoint a) (s : ℝ) (n : ℕ) :
    cfc (fun x : ℝ ↦ (Chebyshev.T ℝ n).eval (s * x)) a = aeval (s • a) (Chebyshev.T ℝ n) := by
  have h : (fun x : ℝ ↦ (Chebyshev.T ℝ n).eval (s * x))
      = fun x : ℝ ↦ (Chebyshev.T ℝ n).eval (s • x) := by
    funext x; rw [smul_eq_mul]
  rw [h, cfc_comp_smul s (fun x : ℝ ↦ (Chebyshev.T ℝ n).eval x) a,
    cfc_polynomial (Chebyshev.T ℝ n) (s • a) ((IsSelfAdjoint.all s).smul ha)]

/-- Lemma 2.6, first inequality, in operator norm, if the Chebyshev coefficients are absolutely
summable. -/
theorem norm_gauss_sub_chebyshev_le_of_summable {a : A} (ha : IsSelfAdjoint a) {ε s E : ℝ}
    (hs : 0 < s) (hc : Summable fun n : ℕ ↦ |chebCoeff ε s E n|)
    (hspec : ∀ x ∈ spectrum ℝ a, |s * x| ≤ 1) (P : ℕ) :
    ‖cfc (fun x : ℝ ↦ gauss ε (E - x)) a
        - ∑ n ∈ range P, chebCoeff ε s E n • aeval (s • a) (Chebyshev.T ℝ n)‖
      ≤ ∑' n : ℕ, |chebCoeff ε s E (n + P)| := by
  have hg : Continuous fun x : ℝ ↦ gauss ε (E - x) := by unfold gauss; fun_prop
  have ht : ∀ n : ℕ, Continuous fun x : ℝ ↦ (Chebyshev.T ℝ n).eval (s * x) := fun n ↦ by fun_prop
  have h1 : ∑ n ∈ range P, chebCoeff ε s E n • aeval (s • a) (Chebyshev.T ℝ n)
      = cfc (fun x : ℝ ↦ ∑ n ∈ range P, chebCoeff ε s E n * (Chebyshev.T ℝ n).eval (s * x)) a := by
    have hfun : (fun x : ℝ ↦ ∑ n ∈ range P, chebCoeff ε s E n * (Chebyshev.T ℝ n).eval (s * x))
        = ∑ n ∈ range P, fun x : ℝ ↦ chebCoeff ε s E n * (Chebyshev.T ℝ n).eval (s * x) := by
      funext x; simp
    rw [hfun, cfc_sum _ a (range P) (fun n _ ↦ ((ht n).const_mul _).continuousOn)]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [cfc_const_mul _ _ a (ht n).continuousOn, cfc_chebyshev_eq_aeval ha]
  have hcs : Continuous fun x : ℝ ↦
      ∑ n ∈ range P, chebCoeff ε s E n * (Chebyshev.T ℝ n).eval (s * x) :=
    continuous_finsetSum _ fun n _ ↦ (ht n).const_mul _
  rw [h1, ← cfc_sub (fun x : ℝ ↦ gauss ε (E - x)) _ a hg.continuousOn hcs.continuousOn]
  refine norm_cfc_le (tsum_nonneg fun n ↦ abs_nonneg _) fun x hx ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_gauss_sub_partial_le_of_summable hs hc P (hspec x hx)

/-- **Lemma 2.6, first inequality, in operator norm.** -/
theorem norm_gauss_sub_chebyshev_le {a : A} (ha : IsSelfAdjoint a) {ε s E : ℝ} (hε : 0 < ε)
    (hs : 0 < s) (hE : |s * E| < 1) (hspec : ∀ x ∈ spectrum ℝ a, |s * x| ≤ 1) (P : ℕ) :
    ‖cfc (fun x : ℝ ↦ gauss ε (E - x)) a
        - ∑ n ∈ range P, chebCoeff ε s E n • aeval (s • a) (Chebyshev.T ℝ n)‖
      ≤ ∑' n : ℕ, |chebCoeff ε s E (n + P)| :=
  norm_gauss_sub_chebyshev_le_of_summable ha hs (summable_abs_chebCoeff hε hs hE) hspec P

end CStar

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Lemma 2.6.** For a bounded self-adjoint operator `A` with `σ(sA) ⊂ [-1, 1]`, a vector `v`
with `‖v‖ ≤ 1`, and under `Psε ≥ 1`, `P²s³ε³ ≤ 1`, `|sE| ≤ 1/2`:
`|⟨v, δ_ε(E - A) v⟩ - ⟨v, δ_ε^P(E, A) v⟩| ≤ ∑_{n ≥ P} |c_n(E)| ≤ 20/(π P s ε²) e^{-P²s²ε²/2}`,
where `δ_ε^P(E, A) = ∑_{n<P} c_n(E) T_n(sA)`. -/
theorem errorP {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {ε s E : ℝ} (hε : 0 < ε) (hs : 0 < s)
    (hE : |s * E| ≤ 1 / 2) (hspec : ∀ x ∈ spectrum ℝ T, |s * x| ≤ 1) {P : ℕ}
    (hP1 : 1 ≤ P * s * ε) (hP2 : (P : ℝ) ^ 2 * s ^ 3 * ε ^ 3 ≤ 1) (v : H) (hv : ‖v‖ ≤ 1) :
    ‖inner ℂ v (cfc (fun x : ℝ ↦ gauss ε (E - x)) T v)
        - inner ℂ v ((∑ n ∈ range P, chebCoeff ε s E n • aeval (s • T) (Chebyshev.T ℝ n)) v)‖
      ≤ ∑' n : ℕ, |chebCoeff ε s E (n + P)|
    ∧ ∑' n : ℕ, |chebCoeff ε s E (n + P)|
      ≤ 20 / (Real.pi * P * s * ε ^ 2) * Real.exp (-(P ^ 2 * s ^ 2 * ε ^ 2 / 2)) := by
  refine ⟨?_, chebCoeff_tail_le_gaussian hε hs hE hP1 hP2⟩
  have hE' : |s * E| < 1 := by linarith
  have hop := norm_gauss_sub_chebyshev_le hT hε hs hE' hspec P
  rw [← inner_sub_right, ← sub_apply]
  have hvv : ‖v‖ * ‖v‖ ≤ 1 := by nlinarith [norm_nonneg v]
  set X := cfc (fun x : ℝ ↦ gauss ε (E - x)) T
      - ∑ n ∈ range P, chebCoeff ε s E n • aeval (s • T) (Chebyshev.T ℝ n) with hX
  calc ‖inner ℂ v (X v)‖ ≤ ‖v‖ * ‖X v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖X‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖X‖ * (‖v‖ * ‖v‖) := by ring
    _ ≤ ‖X‖ * 1 := mul_le_mul_of_nonneg_left hvv (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact hop

end Hilbert

end DosProofs
