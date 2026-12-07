import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Assembly steps: weighted sums of diagonal entries, the triangle inequality, the density step

* `weighted_sum_sub_le`: the functionals `𝒯_N`, `𝒯_N^W` are sums of diagonal entries with
  nonnegative weights of sum at most `1`; a bound for every entry is a bound for the sum. This is
  the step used in the proofs of Lemma 2.3 (first inequality) and of the Chebyshev term of
  Theorem 2.16.
* `accumulated_error`: the triangle inequality along the chain of approximations
  `𝒟 → N → τ → W → L → P` of Theorem 2.16.
* `tendsto_of_uniform_approx`: Step 4 of the proof of Theorem 2.14. If the averages of the
  diagonal entries of `p(H)` converge to `𝒯 p(Ĥ)` for every polynomial `p`, and `f` is
  approximated within `η` by such a `p` in both quantities, then the averages for `f` converge to
  `𝒯 f(Ĥ)`.
-/

namespace DosProofs

open Finset Filter Topology

/-- A bound for every entry is a bound for a weighted sum with nonnegative weights of sum at
most `1`. -/
theorem weighted_sum_sub_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (a b : ι → ℂ) (c : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i ≤ 1) (hc : 0 ≤ c)
    (h : ∀ i ∈ s, ‖a i - b i‖ ≤ c) :
    ‖∑ i ∈ s, (w i : ℂ) * a i - ∑ i ∈ s, (w i : ℂ) * b i‖ ≤ c := by
  rw [← sum_sub_distrib]
  calc ‖∑ i ∈ s, ((w i : ℂ) * a i - (w i : ℂ) * b i)‖
      ≤ ∑ i ∈ s, ‖(w i : ℂ) * a i - (w i : ℂ) * b i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, w i * c := by
        refine sum_le_sum fun i hi ↦ ?_
        rw [← mul_sub, Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i hi)]
        exact mul_le_mul_of_nonneg_left (h i hi) (hw i hi)
    _ = (∑ i ∈ s, w i) * c := by rw [sum_mul]
    _ ≤ 1 * c := mul_le_mul_of_nonneg_right hsum hc
    _ = c := one_mul c

/-- The triangle inequality of Theorem 2.16: the exact density of states `D`, and its
approximations after the discretization (`DN`), the `τ`-truncation (`Dτ`), the `W`-truncation
(`DW`), the `L`-truncation (`DL`) and the Chebyshev approximation (`DP`). -/
theorem accumulated_error (D DN Dτ DW DL DP : ℂ) (eN eτ eW eL eP : ℝ)
    (hN : ‖D - DN‖ ≤ eN) (hτ : ‖DN - Dτ‖ ≤ eτ) (hW : ‖Dτ - DW‖ ≤ eW) (hL : ‖DW - DL‖ ≤ eL)
    (hP : ‖DL - DP‖ ≤ eP) : ‖D - DP‖ ≤ eN + eτ + eW + eL + eP := by
  have h : D - DP = (D - DN) + (DN - Dτ) + (Dτ - DW) + (DW - DL) + (DL - DP) := by ring
  rw [h]
  have h1 := norm_add_le ((D - DN) + (DN - Dτ) + (Dτ - DW) + (DW - DL)) (DL - DP)
  have h2 := norm_add_le ((D - DN) + (DN - Dτ) + (Dτ - DW)) (DW - DL)
  have h3 := norm_add_le ((D - DN) + (DN - Dτ)) (Dτ - DW)
  have h4 := norm_add_le (D - DN) (DN - Dτ)
  linarith

/-- **Step 4 of the proof of Theorem 2.14.** `a r` are the averages of the diagonal entries of
`f(H)` over `Ω_r` and `A = 𝒯 f(Ĥ)`. For every `η > 0` there are averages `b r` (those of `p(H)`
for a polynomial `p`) and a number `B = 𝒯 p(Ĥ)` with `‖a r - b r‖ ≤ η` for all `r`,
`‖A - B‖ ≤ η` and `b r → B`. Then `a r → A`. -/
theorem tendsto_of_uniform_approx {α : Type*} {l : Filter α} (a : α → ℂ) (A : ℂ)
    (h : ∀ η > 0, ∃ (b : α → ℂ) (B : ℂ), (∀ r, ‖a r - b r‖ ≤ η) ∧ ‖A - B‖ ≤ η ∧
      Tendsto b l (𝓝 B)) :
    Tendsto a l (𝓝 A) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨b, B, hab, hAB, hb⟩ := h (ε / 4) (by linarith)
  rw [Metric.tendsto_nhds] at hb
  filter_upwards [hb (ε / 4) (by linarith)] with r hr
  rw [dist_eq_norm] at hr ⊢
  have h1 : a r - A = (a r - b r) + (b r - B) - (A - B) := by ring
  rw [h1]
  have h2 := norm_sub_le ((a r - b r) + (b r - B)) (A - B)
  have h3 := norm_add_le (a r - b r) (b r - B)
  have h4 := hab r
  linarith

end DosProofs
