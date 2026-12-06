import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The trapezoidal rule for periodic functions with exponentially decaying Fourier coefficients

This is the one-dimensional estimate behind Lemma 2.2 (the manuscript cites Theorem 9.28 of
Kress, *Numerical Analysis*, for it). Let `g(x) = ∑_m c_m e^{2πi m x}` with summable
coefficients; `c_0` is the mean of `g` over a period.

* `sum_exp_eq`: `∑_{k<N} e^{2πi m k/N}` is `N` if `N ∣ m` and `0` otherwise.
* `trapezoid_alias`: `(1/N) ∑_{k<N} g(k/N) = ∑_j c_{Nj}` (aliasing).
* `trapezoid_error`: if `‖c_m‖ ≤ M e^{-ρ|m|}` with `ρ > 0`, then
  `‖(1/N) ∑_{k<N} g(k/N) - c_0‖ ≤ 2M / (e^{ρN} - 1)`.

That the Fourier coefficients of a function analytic in a strip decay in this way, and the
analyticity of the diagonal entries of `f(Ĥ_q)` in `q`, are not part of this file.
-/

namespace DosProofs

open Complex Finset

/-- `∑_{k<N} e^{2πi m k/N}` is `N` if `N` divides `m` and `0` otherwise. -/
theorem sum_exp_eq (N : ℕ) (hN : 0 < N) (m : ℤ) :
    ∑ k ∈ range N, exp (2 * Real.pi * I * m * k / N) = if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set z : ℂ := exp (2 * Real.pi * I * m / N) with hz
  have hpow : ∀ k : ℕ, exp (2 * Real.pi * I * m * k / N) = z ^ k := by
    intro k
    rw [hz, ← exp_nat_mul]
    congr 1
    ring
  simp only [hpow]
  have hzN : z ^ N = 1 := by
    rw [hz, ← exp_nat_mul]
    have : (N : ℂ) * (2 * Real.pi * I * m / N) = m * (2 * Real.pi * I) := by field_simp
    rw [this, exp_int_mul_two_pi_mul_I]
  by_cases hdiv : (N : ℤ) ∣ m
  · obtain ⟨j, rfl⟩ := hdiv
    have hz1 : z = 1 := by
      rw [hz]
      have : (2 * Real.pi * I * ((N * j : ℤ) : ℂ) / N) = j * (2 * Real.pi * I) := by
        push_cast; field_simp
      rw [this, exp_int_mul_two_pi_mul_I]
    simp [hz1]
  · have hz1 : z ≠ 1 := by
      intro h
      rw [hz, exp_eq_one_iff] at h
      obtain ⟨n, hn⟩ := h
      apply hdiv
      refine ⟨n, ?_⟩
      have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, I_ne_zero]
      have h2 : (m : ℂ) = (N : ℂ) * n := by
        have hn' := (div_eq_iff hN0).mp hn
        have h3 : (2 * Real.pi * I) * (m : ℂ) = (2 * Real.pi * I) * ((N : ℂ) * n) := by
          rw [hn']; ring
        exact mul_left_cancel₀ hpi h3
      exact_mod_cast h2
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdiv), geom_sum_eq hz1, hzN, sub_self, zero_div]

/-- **Aliasing.** The trapezoidal rule with `N` nodes applied to
`g(x) = ∑_m c_m e^{2πi m x}` gives `∑_j c_{Nj}`. -/
theorem trapezoid_alias (c : ℤ → ℂ) (hc : Summable fun m ↦ ‖c m‖) (N : ℕ) (hN : 0 < N) :
    (1 / (N : ℂ)) * ∑ k ∈ range N, ∑' m : ℤ, c m * exp (2 * Real.pi * I * m * k / N)
      = ∑' j : ℤ, c (N * j) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum : ∀ k ∈ range N, Summable fun m : ℤ ↦ c m * exp (2 * Real.pi * I * m * k / N) := by
    intro k _
    apply Summable.of_norm
    refine hc.congr fun m ↦ ?_
    have him : (2 * Real.pi * I * m * k / N : ℂ) = ((2 * Real.pi * m * k / N : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [Complex.norm_mul, him, norm_exp_ofReal_mul_I, mul_one]
  rw [← Summable.tsum_finsetSum hsum]
  simp only [← mul_sum, sum_exp_eq N hN]
  rw [← tsum_mul_left]
  have hinj : Function.Injective fun j : ℤ ↦ (N : ℤ) * j := by
    intro a b hab
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hN.ne') hab
  have hsupp : Function.support (fun m : ℤ ↦ (1 / (N : ℂ)) * (c m * if (N : ℤ) ∣ m then (N : ℂ) else 0))
      ⊆ Set.range fun j : ℤ ↦ (N : ℤ) * j := by
    intro m hm
    by_contra hmem
    apply hm
    have hnd : ¬ (N : ℤ) ∣ m := fun ⟨j, hj⟩ ↦ hmem ⟨j, hj.symm⟩
    simp [hnd]
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun j ↦ ?_
  have hd : (N : ℤ) ∣ (N : ℤ) * j := Dvd.intro j rfl
  simp only [hd, ite_true]
  field_simp

/-- The geometric bound `∑_{j ≠ 0} M r^{|j|} = 2 M r / (1 - r)`. -/
theorem hasSum_two_sided (M r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun j : ℤ ↦ if j = 0 then 0 else M * r ^ j.natAbs) (2 * (M * r / (1 - r))) := by
  have hne : (1 - r) ≠ 0 := by linarith
  have hg := (hasSum_geometric_of_lt_one h0 h1).mul_left M
  have hfun1 : (fun n : ℕ ↦ if ((n : ℤ) = 0) then (0 : ℝ) else M * r ^ (n : ℤ).natAbs)
      = fun n : ℕ ↦ M * r ^ n - if n = 0 then M else 0 := by
    funext n
    by_cases hn : n = 0
    · subst hn; simp
    · have hn' : ¬ ((n : ℤ) = 0) := by exact_mod_cast hn
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn'), ite_eq_right_iff.mpr (fun h ↦ absurd h hn),
        Int.natAbs_natCast, sub_zero]
  have hpos : HasSum (fun n : ℕ ↦ if ((n : ℤ) = 0) then (0 : ℝ) else M * r ^ (n : ℤ).natAbs)
      (M * r / (1 - r)) := by
    have h := hg.sub (hasSum_ite_eq (0 : ℕ) M)
    have hval : M * (1 - r)⁻¹ - M = M * r / (1 - r) := by field_simp; ring
    rw [hval] at h
    rw [hfun1]
    exact h
  have hfun2 : (fun n : ℕ ↦ if (-((n : ℤ) + 1) = 0) then (0 : ℝ)
      else M * r ^ (-((n : ℤ) + 1)).natAbs) = fun n : ℕ ↦ M * r * r ^ n := by
    funext n
    have h1 : ¬ (-((n : ℤ) + 1) = 0) := by omega
    have h2 : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), h2, pow_succ]
    ring
  have hneg : HasSum (fun n : ℕ ↦ if (-((n : ℤ) + 1) = 0) then (0 : ℝ)
      else M * r ^ (-((n : ℤ) + 1)).natAbs) (M * r / (1 - r)) := by
    have h := (hasSum_geometric_of_lt_one h0 h1).mul_left (M * r)
    have hval : M * r * (1 - r)⁻¹ = M * r / (1 - r) := by field_simp
    rw [hval] at h
    rw [hfun2]
    exact h
  have h := HasSum.of_nat_of_neg_add_one
    (f := fun j : ℤ ↦ if j = 0 then (0 : ℝ) else M * r ^ j.natAbs) hpos hneg
  have h2 : 2 * (M * r / (1 - r)) = M * r / (1 - r) + M * r / (1 - r) := by ring
  rw [h2]
  exact h

/-- **The error of the trapezoidal rule.** If `‖c_m‖ ≤ M e^{-ρ|m|}` with `ρ > 0`, then the
trapezoidal rule with `N` nodes applied to `g(x) = ∑_m c_m e^{2πi m x}` differs from the mean
`c_0` of `g` by at most `2M / (e^{ρN} - 1)`. -/
theorem trapezoid_error (c : ℤ → ℂ) (M ρ : ℝ) (hρ : 0 < ρ)
    (hc : ∀ m : ℤ, ‖c m‖ ≤ M * Real.exp (-(ρ * m.natAbs))) (N : ℕ) (hN : 0 < N) :
    ‖(1 / (N : ℂ)) * ∑ k ∈ range N, ∑' m : ℤ, c m * exp (2 * Real.pi * I * m * k / N) - c 0‖
      ≤ 2 * M / (Real.exp (ρ * N) - 1) := by
  -- summability of the coefficients
  have hr0 : ∀ t : ℝ, 0 < t → Real.exp (-t) < 1 := fun t ht ↦ by
    have h := Real.exp_lt_exp.mpr (show -t < 0 by linarith)
    rwa [Real.exp_zero] at h
  have hpow : ∀ (t : ℝ) (n : ℕ), Real.exp (-(t * n)) = Real.exp (-t) ^ n := by
    intro t n
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hsumm : Summable fun m : ℤ ↦ ‖c m‖ := by
    have h1 := (hasSum_two_sided M (Real.exp (-ρ)) (Real.exp_pos _).le (hr0 ρ hρ)).summable
    have h2 : Summable fun j : ℤ ↦ if j = 0 then M else 0 := (hasSum_ite_eq (0 : ℤ) M).summable
    refine Summable.of_nonneg_of_le (fun m ↦ norm_nonneg _) (fun m ↦ ?_) (h1.add h2)
    by_cases hm : m = 0
    · subst hm
      have := hc 0
      simpa using this
    · simp only [hm, ite_false, add_zero]
      rw [← hpow]
      exact hc m
  rw [trapezoid_alias c hsumm N hN]
  have hinj : Function.Injective fun j : ℤ ↦ (N : ℤ) * j := by
    intro a b hab
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hN.ne') hab
  have hS : HasSum (fun j : ℤ ↦ c (N * j)) (∑' j : ℤ, c (N * j)) :=
    ((Summable.of_norm hsumm).comp_injective hinj).hasSum
  have hD := hS.sub (hasSum_ite_eq (0 : ℤ) (c 0))
  have hρN : 0 < ρ * N := mul_pos hρ (Nat.cast_pos.mpr hN)
  have hB := hasSum_two_sided M (Real.exp (-(ρ * N))) (Real.exp_pos _).le (hr0 _ hρN)
  have hle := hD.norm_le_of_bounded hB (fun j ↦ ?_)
  · refine hle.trans (le_of_eq ?_)
    have he : Real.exp (-(ρ * N)) = (Real.exp (ρ * N))⁻¹ := Real.exp_neg _
    have hgt : 1 < Real.exp (ρ * N) := by
      have h := Real.exp_lt_exp.mpr hρN
      rwa [Real.exp_zero] at h
    have hne : Real.exp (ρ * N) - 1 ≠ 0 := by linarith
    have hpos : Real.exp (ρ * N) ≠ 0 := (Real.exp_pos _).ne'
    rw [he]
    field_simp
  · by_cases hj : j = 0
    · subst hj; simp
    · simp only [hj, ite_false, sub_zero]
      have h := hc (N * j)
      have habs : ((N : ℤ) * j).natAbs = N * j.natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      rw [habs] at h
      rw [← hpow]
      convert h using 3
      push_cast
      ring

end DosProofs
