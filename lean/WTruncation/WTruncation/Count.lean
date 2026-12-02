import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The ring count `N_W` and the exponents of the bound

* `ringCount W₀ W h = ⌊(W - W₀)/h⌋`, the number `N_W` of the lemma, where `h` is the bound
  `max 2 |sin((θ_j - θ_k)/2)| (τ + W)` for the change of the shifted momentum across one entry.
* `width_le`: equation (width), `h ≤ (W - W₀)/N_W` if `N_W ≥ 1`.
* `ceil_half_le_sub`, `ceil_half_le`: the exponents of Steps 6 and 7.
* `decay_eq_exp`: `(2/(2+α))^(2n) = exp(-2 ln((2+α)/2) n)`, the form of the bound (2.73).
-/

namespace WTruncation

/-- The ring count `N_W = ⌊(W - W₀)/h⌋` of the lemma. -/
noncomputable def ringCount (W₀ W h : ℝ) : ℕ := ⌊(W - W₀) / h⌋₊

/-- `N_W = 0` if `W ≤ W₀`. -/
theorem ringCount_eq_zero {W₀ W h : ℝ} (hh : 0 < h) (hW : W ≤ W₀) : ringCount W₀ W h = 0 := by
  unfold ringCount
  apply Nat.floor_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le

/-- If `N_W ≥ 1`, then `N_W ≤ (W - W₀)/h`. -/
theorem ringCount_le {W₀ W h : ℝ} (hN : ringCount W₀ W h ≠ 0) :
    (ringCount W₀ W h : ℝ) ≤ (W - W₀) / h := by
  unfold ringCount at hN ⊢
  apply Nat.floor_le
  by_contra hneg
  push Not at hneg
  exact hN (Nat.floor_of_nonpos hneg.le)

/-- If `N_W ≥ 1`, then `W₀ < W`. -/
theorem lt_of_ringCount_ne_zero {W₀ W h : ℝ} (hh : 0 < h) (hN : ringCount W₀ W h ≠ 0) :
    W₀ < W := by
  by_contra hcon
  push Not at hcon
  exact hN (ringCount_eq_zero hh hcon)

/-- Equation (width): if `N_W ≥ 1`, the ring width `(W - W₀)/N_W` is at least `h`. -/
theorem width_le {W₀ W h : ℝ} (hh : 0 < h) (hN : ringCount W₀ W h ≠ 0) :
    h ≤ (W - W₀) / ringCount W₀ W h := by
  have h1 := ringCount_le hN
  have hpos : (0 : ℝ) < ringCount W₀ W h := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [le_div_iff₀ hh] at h1
  rw [le_div_iff₀ hpos]
  linarith

/-- `⌊N/2⌋` as a natural-number division. -/
theorem floor_half (N : ℕ) : ⌊(N : ℝ) / 2⌋₊ = N / 2 := by
  have h := Nat.floor_div_eq_div (K := ℝ) N 2
  simpa using h

/-- `⌈N/2⌉ = (N + 1)/2` (natural-number division). -/
theorem ceil_half (N : ℕ) : ⌈(N : ℝ) / 2⌉₊ = (N + 1) / 2 := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' N
  · have e1 : ((2 * j : ℕ) : ℝ) / 2 = (j : ℝ) := by
      push_cast
      ring
    have e2 : (2 * j + 1) / 2 = j := by omega
    rw [e1, e2, Nat.ceil_natCast]
  · have e2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    rw [e2, Nat.ceil_eq_iff (by omega)]
    push_cast
    constructor <;> linarith

/-- Step 6: if the zero label lies in the ring `k ≤ ⌊N/2⌋`, there are at least `⌈N/2⌉` rings
between it and the outer set. -/
theorem ceil_half_le_sub {N k : ℕ} (hk : k ≤ N / 2) : (N + 1) / 2 ≤ N - k := by
  omega

/-- Step 7: if the zero label lies in the ring `k > ⌊N/2⌋`, there are at least `⌈N/2⌉` rings
between it and the core. -/
theorem ceil_half_le {N k : ℕ} (hk : N / 2 < k) : (N + 1) / 2 ≤ k := by
  omega

/-- The decay factor of the bound: `(2/(2+α))^(2n) = exp(-2 ln((2+α)/2) n)`. -/
theorem decay_eq_exp (α : ℝ) (hα : 0 < α) (n : ℕ) :
    (2 / (2 + α)) ^ (2 * n) = Real.exp (-2 * Real.log ((2 + α) / 2) * n) := by
  have hx : 0 < (2 + α) / 2 := by positivity
  have e : -2 * Real.log ((2 + α) / 2) * n = ((2 * n : ℕ) : ℝ) * (-Real.log ((2 + α) / 2)) := by
    push_cast
    ring
  rw [e, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hx, inv_div]

/-- The decay factor is monotone in the number of rings. -/
theorem decay_antitone (α : ℝ) (hα : 0 < α) {n n' : ℕ} (h : n ≤ n') :
    (2 / (2 + α)) ^ (2 * n') ≤ (2 / (2 + α)) ^ (2 * n) := by
  have h0 : (0 : ℝ) ≤ 2 / (2 + α) := by positivity
  have h1 : 2 / (2 + α) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  exact pow_le_pow_of_le_one h0 h1 (by omega)

/-- Step 6: for `k ≤ ⌊N/2⌋`, `(2/(2+α))^(2(N-k)) ≤ (2/(2+α))^(2⌈N/2⌉)`. -/
theorem decay_le_of_le_half (α : ℝ) (hα : 0 < α) {N k : ℕ} (hk : k ≤ N / 2) :
    (2 / (2 + α)) ^ (2 * (N - k)) ≤ (2 / (2 + α)) ^ (2 * ((N + 1) / 2)) :=
  decay_antitone α hα (ceil_half_le_sub hk)

/-- Step 7: for `k > ⌊N/2⌋`, `(2/(2+α))^(2k) ≤ (2/(2+α))^(2⌈N/2⌉)`. -/
theorem decay_le_of_half_lt (α : ℝ) (hα : 0 < α) {N k : ℕ} (hk : N / 2 < k) :
    (2 / (2 + α)) ^ (2 * k) ≤ (2 / (2 + α)) ^ (2 * ((N + 1) / 2)) :=
  decay_antitone α hα (ceil_half_le hk)

end WTruncation
