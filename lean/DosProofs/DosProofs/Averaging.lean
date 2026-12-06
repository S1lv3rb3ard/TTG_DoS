import Mathlib.Analysis.Normed.Group.Tannery
import DosProofs.Characters

/-!
# The averaging step of Theorem 2.14 (Step 2 of its proof)

In the manuscript, the diagonal entry `[Hⁿ]_{(R,jα)}^{(R,jα)}` is a series
`∑_G e^{-i(G_k+G_l)·(R+τ)} c_G` with `∑_G |c_G| ≤ Mⁿ` (equation (S2.x), Step 1), and Step 2
averages it over the lattice points `R` of norm less than `r`. By Lemma S2.2 and dominated
convergence for series, the average tends to the sum of the `c_G` whose wave vector is in the
reciprocal lattice.

* `charAvg`: the average of `e^{iv·R}` over the lattice ball; `norm_charAvg_le_one`.
* `average_series_tendsto`: the limit of the averages of `∑_i c_i e^{i v_i·R}`.
* `average_series_tendsto_single`: the case of the manuscript, where exactly one index `i₀` has
  its wave vector in the reciprocal lattice (by Assumption 2.2, the index `G = 0`); the limit is
  `c_{i₀}`.
-/

namespace DosProofs

open Finset Complex Filter Topology

/-- The average of `e^{iv·R}` over the lattice points `R` of norm less than `r`. -/
noncomputable def charAvg (a b v : ℂ) (r : ℝ) : ℂ :=
  (∑ p ∈ latticeBall a b r, exp (I * (dot v (pt a b p) : ℝ))) / (#(latticeBall a b r) : ℂ)

theorem norm_charAvg_le_one (a b v : ℂ) (r : ℝ) : ‖charAvg a b v r‖ ≤ 1 := by
  rw [charAvg, norm_div, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos #(latticeBall a b r) with h0 | hpos
  · rw [h0]; simp
  · have hpos' : (0 : ℝ) < #(latticeBall a b r) := by exact_mod_cast hpos
    rw [div_le_one hpos']
    calc ‖∑ p ∈ latticeBall a b r, exp (I * (dot v (pt a b p) : ℝ))‖
        ≤ ∑ p ∈ latticeBall a b r, ‖exp (I * (dot v (pt a b p) : ℝ))‖ := norm_sum_le _ _
      _ = #(latticeBall a b r) := by
          rw [sum_congr rfl fun p _ ↦ norm_exp_I_mul _, sum_const, nsmul_eq_mul, mul_one]

open Classical in
/-- **Step 2 of the proof of Theorem 2.14.** For an absolutely summable family `c` and wave
vectors `v`, the average over the lattice ball of `R ↦ ∑_i c_i e^{i v_i·R}` tends to the sum of
the `c_i` with `v_i` in the reciprocal lattice. -/
theorem average_series_tendsto {ι : Type*} {a b : ℂ} (h : ((starRingEnd ℂ) a * b).im ≠ 0)
    (c v : ι → ℂ) (hc : Summable fun i ↦ ‖c i‖) :
    Tendsto (fun r : ℝ ↦ (∑ p ∈ latticeBall a b r,
        ∑' i, c i * exp (I * (dot (v i) (pt a b p) : ℝ))) / (#(latticeBall a b r) : ℂ))
      atTop (𝓝 (∑' i, if IsReciprocal a b (v i) then c i else 0)) := by
  have hsumm : ∀ p : ℤ × ℤ, Summable fun i ↦ c i * exp (I * (dot (v i) (pt a b p) : ℝ)) :=
    fun p ↦ Summable.of_norm_bounded hc fun i ↦ by
      rw [Complex.norm_mul, norm_exp_I_mul, mul_one]
  have key : ∀ r : ℝ, (∑ p ∈ latticeBall a b r,
        ∑' i, c i * exp (I * (dot (v i) (pt a b p) : ℝ))) / (#(latticeBall a b r) : ℂ)
      = ∑' i, c i * charAvg a b (v i) r := by
    intro r
    rw [← Summable.tsum_finsetSum fun p _ ↦ hsumm p, ← tsum_div_const]
    refine tsum_congr fun i ↦ ?_
    rw [charAvg, ← mul_sum, mul_div_assoc]
  have hlim : Tendsto (fun r : ℝ ↦ ∑' i, c i * charAvg a b (v i) r) atTop
      (𝓝 (∑' i, if IsReciprocal a b (v i) then c i else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hc (fun i ↦ ?_)
      (Eventually.of_forall fun r i ↦ ?_)
    · by_cases hi : IsReciprocal a b (v i)
      · simpa [hi, charAvg] using (character_average_tendsto_one h hi).const_mul (c i)
      · simpa [hi, charAvg] using (character_average_tendsto_zero h hi).const_mul (c i)
    · rw [Complex.norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_charAvg_le_one a b (v i) r)
  exact hlim.congr fun r ↦ (key r).symm

/-- The case of the manuscript: exactly one index has its wave vector in the reciprocal lattice,
and the limit of the averages is its coefficient. -/
theorem average_series_tendsto_single {ι : Type*} {a b : ℂ} (h : ((starRingEnd ℂ) a * b).im ≠ 0)
    (c v : ι → ℂ) (hc : Summable fun i ↦ ‖c i‖) (i₀ : ι)
    (hv : ∀ i, IsReciprocal a b (v i) ↔ i = i₀) :
    Tendsto (fun r : ℝ ↦ (∑ p ∈ latticeBall a b r,
        ∑' i, c i * exp (I * (dot (v i) (pt a b p) : ℝ))) / (#(latticeBall a b r) : ℂ))
      atTop (𝓝 (c i₀)) := by
  classical
  have := average_series_tendsto h c v hc
  have hsum : (∑' i, if IsReciprocal a b (v i) then c i else 0) = c i₀ := by
    rw [tsum_eq_single i₀]
    · simp only [eq_true ((hv i₀).mpr rfl), ite_true]
    · intro i hi
      simp only [eq_false fun hrec ↦ hi ((hv i).mp hrec), ite_false]
  rwa [hsum] at this

end DosProofs
