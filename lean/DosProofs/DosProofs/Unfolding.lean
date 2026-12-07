import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Group.Integral

/-!
# The integral identity of Proposition 2.3 (ii)

The plane is `ℂ ≅ ℝ²` with Lebesgue measure. For a countable subgroup `Λ` (the moiré reciprocal
lattice), a fundamental domain `D` of `Λ` (the cell `K̃ + Γ^*_{m(j)}`), a measurable set `B` (the
disk `B_W(K̃)`) and a function `F` that is integrable on `B`,

  `∫_B F(q) dq = ∫_D ∑_{G ∈ Λ, q + G ∈ B} F(q + G) dq`.

This is equation (2.90) before the symmetry (2.88) is applied to the terms of the sum.
-/

namespace DosProofs

open MeasureTheory Set

theorem integral_eq_integral_tsum_translates (Λ : AddSubgroup ℂ) [Countable Λ] {D : Set ℂ}
    (hD : IsAddFundamentalDomain Λ D volume) {B : Set ℂ} (hB : MeasurableSet B) {F : ℂ → ℂ}
    (hF : IntegrableOn F B) :
    ∫ q in B, F q = ∫ q in D, ∑' G : Λ, B.indicator F (q + G) := by
  set f : ℂ → ℂ := B.indicator F with hf_def
  have hf : Integrable f := hF.integrable_indicator hB
  have h1 : ∫ q in B, F q = ∫ q, f q := (integral_indicator hB).symm
  have h2 := hD.integral_eq_tsum' f hf
  have h3 : ∑' g : Λ, ∫ x in D, f (-g +ᵥ x) = ∑' g : Λ, ∫ x in D, f (x + g) := by
    rw [← (Equiv.neg Λ).tsum_eq]
    refine tsum_congr fun g ↦ ?_
    simp [AddSubgroup.vadd_def, add_comm]
  rw [h1, h2, h3]
  symm
  refine integral_tsum (fun g ↦ ?_) ?_
  · exact (hf.comp_add_right (g : ℂ)).aestronglyMeasurable.restrict
  · have h4 := hD.lintegral_eq_tsum' (fun x ↦ ‖f x‖ₑ)
    have h5 : ∑' g : Λ, ∫⁻ x in D, ‖f (-g +ᵥ x)‖ₑ = ∑' g : Λ, ∫⁻ x in D, ‖f (x + g)‖ₑ := by
      rw [← (Equiv.neg Λ).tsum_eq]
      refine tsum_congr fun g ↦ ?_
      simp [AddSubgroup.vadd_def, add_comm]
    rw [← h5, ← h4]
    exact hf.2.ne

/-- **Proposition 2.3 (ii), equation (2.90)**, for the disk `B_W(K̃)`: the sum is over the
`G ∈ Λ` with `‖q - K̃ + G‖ < W`. -/
theorem integral_ball_eq_integral_cell (Λ : AddSubgroup ℂ) [Countable Λ] {D : Set ℂ}
    (hD : IsAddFundamentalDomain Λ D volume) (Kt : ℂ) (W : ℝ) {F : ℂ → ℂ}
    (hF : IntegrableOn F (Metric.ball Kt W)) :
    ∫ q in Metric.ball Kt W, F q
      = ∫ q in D, ∑' G : Λ, (if ‖q - Kt + G‖ < W then F (q + G) else 0) := by
  rw [integral_eq_integral_tsum_translates Λ hD measurableSet_ball hF]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ tsum_congr fun G ↦ ?_)
  have h : q + (G : ℂ) ∈ Metric.ball Kt W ↔ ‖q - Kt + G‖ < W := by
    rw [Metric.mem_ball, dist_eq_norm]
    have : q + (G : ℂ) - Kt = q - Kt + G := by ring
    rw [this]
  by_cases hq : ‖q - Kt + G‖ < W
  · rw [indicator_of_mem (h.mpr hq)]; simp only [hq, ↓reduceIte]
  · rw [indicator_of_notMem (fun h' ↦ hq (h.mp h'))]; simp only [hq, ↓reduceIte]

end DosProofs
