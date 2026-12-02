import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# The hexagonal lattice `ℤ + ℤ ω`

`ω = -1/2 + (√3/2) i`. The reciprocal lattice of a layer is `b (ℤ + ℤ ω)` for a complex number
`b ≠ 0` (for the manuscript, `b = (2π/3a)(3 - √3 i)`, the first column of `B`; the second column
is `b ω`). The lattice `(B_t - B_j) ℤ²` of Lemma S2.2 is `(e^{iθ_t} - e^{iθ_j}) b (ℤ + ℤ ω)`.

This file proves the facts of Lemma S2.2 (ii), (iii) for the lattice `ℤ + ℤ ω`:

* `sq_norm_eis`: `|m₁ + m₂ ω|² = m₁² - m₁ m₂ + m₂²`, equation (S2.59);
* `qf_eq_one_iff`, `qf_ne_two`, `eq_zero_or_mem_S_of_qf_lt_three`: the form is `1` exactly on
  `S = {±e₁, ±e₂, ±(e₁ + e₂)}`, it is never `2`, and it is at least `3` for the other nonzero
  vectors;
* `exists_step_closer`: from a lattice point at distance more than `1/√3` from `p`, one step in
  `S` leads to a lattice point strictly closer to `p`;
* `exists_eis_near`: every point of the plane is within `1/√3` of a lattice point.
-/

namespace WTruncation

open Complex

/-- `ω = -1/2 + (√3/2) i`. -/
noncomputable def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

/-- The lattice point `m₁ + m₂ ω`. -/
noncomputable def eis (m : ℤ × ℤ) : ℂ := (m.1 : ℂ) + (m.2 : ℂ) * ω

/-- The quadratic form `m₁² - m₁ m₂ + m₂²`. -/
def qf (m : ℤ × ℤ) : ℤ := m.1 ^ 2 - m.1 * m.2 + m.2 ^ 2

/-- `S = {±e₁, ±e₂, ±(e₁ + e₂)}`, the set of admissible steps. -/
def S : Set (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}

theorem sqrt3_mul_self : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

theorem ω_re : ω.re = -1 / 2 := rfl

theorem ω_im : ω.im = Real.sqrt 3 / 2 := rfl

/-- `|x + y ω|² = x² - x y + y²` for real `x`, `y`. -/
theorem sq_norm_real_comb (x y : ℝ) : ‖(x : ℂ) + (y : ℂ) * ω‖ ^ 2 = x ^ 2 - x * y + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, ω_re, ω_im]
  linear_combination (y ^ 2 / 4) * sqrt3_mul_self

/-- Equation (S2.59): `|m₁ + m₂ ω|² = m₁² - m₁ m₂ + m₂²`. -/
theorem sq_norm_eis (m : ℤ × ℤ) : ‖eis m‖ ^ 2 = (qf m : ℝ) := by
  have h := sq_norm_real_comb (m.1 : ℝ) (m.2 : ℝ)
  unfold eis qf
  push_cast at h ⊢
  exact h

theorem eis_zero : eis 0 = 0 := by simp [eis]

theorem eis_add (m n : ℤ × ℤ) : eis (m + n) = eis m + eis n := by
  simp only [eis, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

theorem eis_neg (m : ℤ × ℤ) : eis (-m) = -eis m := by
  simp only [eis, Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

theorem eis_sub (m n : ℤ × ℤ) : eis (m - n) = eis m - eis n := by
  rw [sub_eq_add_neg, eis_add, eis_neg, sub_eq_add_neg]

theorem qf_nonneg (m : ℤ × ℤ) : 0 ≤ qf m := by
  unfold qf
  nlinarith [sq_nonneg (2 * m.1 - m.2), sq_nonneg m.2]

theorem qf_eq_zero_iff (m : ℤ × ℤ) : qf m = 0 ↔ m = 0 := by
  constructor
  · intro h
    unfold qf at h
    have h2 : m.2 = 0 := by nlinarith [sq_nonneg (2 * m.1 - m.2), sq_nonneg m.2]
    have h1 : m.1 = 0 := by
      rw [h2] at h
      nlinarith [sq_nonneg m.1]
    exact Prod.ext h1 h2
  · rintro rfl
    rfl

/-- The lattice point `m₁ + m₂ ω` determines `m`. -/
theorem eis_eq_zero_iff (m : ℤ × ℤ) : eis m = 0 ↔ m = 0 := by
  constructor
  · intro h
    have h1 := sq_norm_eis m
    rw [h, norm_zero] at h1
    have h2 : qf m = 0 := by
      have : (qf m : ℝ) = 0 := by rw [← h1]; norm_num
      exact_mod_cast this
    exact (qf_eq_zero_iff m).mp h2
  · rintro rfl
    exact eis_zero

theorem eis_injective : Function.Injective eis := by
  intro m n h
  have h0 : eis (m - n) = 0 := by rw [eis_sub, h, sub_self]
  exact sub_eq_zero.mp ((eis_eq_zero_iff _).mp h0)

/-- Bounds for the coordinates in terms of the form. -/
theorem abs_le_of_qf_le (m : ℤ × ℤ) (N : ℤ) (h : qf m ≤ N ^ 2) (hN : 0 ≤ N) :
    |m.1| ≤ 2 * N ∧ |m.2| ≤ 2 * N := by
  unfold qf at h
  constructor
  · exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (m.1 - 2 * m.2)]) (by linarith)
  · exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (2 * m.1 - m.2)]) (by linarith)

theorem neg_mem_S {m : ℤ × ℤ} (h : m ∈ S) : -m ∈ S := by
  simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The form equals `1` exactly on `S`. -/
theorem qf_eq_one_iff (m : ℤ × ℤ) : qf m = 1 ↔ m ∈ S := by
  constructor
  · intro h
    have hb := abs_le_of_qf_le m 1 (by rw [h]; norm_num) (by norm_num)
    obtain ⟨a, b⟩ := m
    simp only [qf] at h
    simp only [abs_le] at hb
    obtain ⟨⟨ha1, ha2⟩, hb1, hb2⟩ := hb
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    interval_cases a <;> interval_cases b <;> simp_all
  · intro h
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The form is never `2`. -/
theorem qf_ne_two (m : ℤ × ℤ) : qf m ≠ 2 := by
  intro h
  have hb := abs_le_of_qf_le m 2 (by rw [h]; norm_num) (by norm_num)
  obtain ⟨a, b⟩ := m
  simp only [qf] at h
  simp only [abs_le] at hb
  obtain ⟨⟨ha1, ha2⟩, hb1, hb2⟩ := hb
  interval_cases a <;> interval_cases b <;> simp_all

/-- Lemma S2.2 (ii): a lattice vector with form less than `3` is `0` or belongs to `S`. -/
theorem eq_zero_or_mem_S_of_qf_lt_three (m : ℤ × ℤ) (h : qf m < 3) : m = 0 ∨ m ∈ S := by
  have h0 := qf_nonneg m
  have h2 := qf_ne_two m
  have : qf m = 0 ∨ qf m = 1 := by omega
  rcases this with h | h
  · exact Or.inl ((qf_eq_zero_iff m).mp h)
  · exact Or.inr ((qf_eq_one_iff m).mp h)

/-- The steps in `S` have length `1`. -/
theorem norm_eis_of_mem_S {s : ℤ × ℤ} (hs : s ∈ S) : ‖eis s‖ = 1 := by
  have h := sq_norm_eis s
  rw [(qf_eq_one_iff s).mpr hs] at h
  have h1 : ‖eis s‖ ^ 2 = 1 ^ 2 := by rw [h]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp h1

/-- If `x² + x y + y² > 1/4`, one of `±x`, `±y`, `±(x + y)` exceeds `1/2`. -/
theorem exists_gt_half (x y : ℝ) (h : 1 / 4 < x ^ 2 + x * y + y ^ 2) :
    1 / 2 < x ∨ 1 / 2 < -x ∨ 1 / 2 < y ∨ 1 / 2 < -y ∨ 1 / 2 < x + y ∨ 1 / 2 < -(x + y) := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · right; right; right; right; left
    nlinarith [mul_nonneg hx hy]
  · rcases le_total 0 (x + y) with hxy | hxy
    · left
      nlinarith [mul_nonneg hxy (neg_nonneg.mpr hy)]
    · right; right; right; left
      nlinarith [mul_nonneg hx (neg_nonneg.mpr hxy)]
  · rcases le_total 0 (x + y) with hxy | hxy
    · right; right; left
      nlinarith [mul_nonneg hxy (neg_nonneg.mpr hx)]
    · right; left
      nlinarith [mul_nonneg hy (neg_nonneg.mpr hxy)]
  · right; right; right; right; right
    nlinarith [mul_nonneg (neg_nonneg.mpr hx) (neg_nonneg.mpr hy)]

/-- If `|σ| = 1` and `Re(v σ̄) > 1/2`, then `|v - σ| < |v|`. -/
theorem norm_sub_lt_of (v σ : ℂ) (hσ : ‖σ‖ = 1) (h : 1 / 2 < (v * (starRingEnd ℂ) σ).re) :
    ‖v - σ‖ < ‖v‖ := by
  have h1 : ‖v - σ‖ ^ 2 = ‖v‖ ^ 2 - 2 * (v * (starRingEnd ℂ) σ).re + ‖σ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hσ] at h1
  by_contra hcon
  push Not at hcon
  have h2 := pow_le_pow_left₀ (norm_nonneg v) hcon 2
  linarith

/-- `Re(v conj(s₁ + s₂ ω)) = (s₁ - s₂/2) Re v + s₂ (√3/2) Im v`. -/
theorem re_mul_conj_eis (v : ℂ) (s : ℤ × ℤ) :
    (v * (starRingEnd ℂ) (eis s)).re
      = ((s.1 : ℝ) - (s.2 : ℝ) / 2) * v.re + (s.2 : ℝ) * (Real.sqrt 3 / 2) * v.im := by
  simp only [eis, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, ω_re, ω_im]
  ring

/-- **Descent step** (proof of Lemma S2.3): from a lattice point at distance more than `1/√3`
from `p`, one step in `S` leads to a lattice point strictly closer to `p`. -/
theorem exists_step_closer (p : ℂ) (m : ℤ × ℤ) (h : 1 / 3 < ‖p - eis m‖ ^ 2) :
    ∃ s ∈ S, ‖p - eis (m + s)‖ < ‖p - eis m‖ := by
  have hq : (p - eis m).re ^ 2
      + (p - eis m).re * (-(p - eis m).re / 2 + Real.sqrt 3 / 2 * (p - eis m).im)
      + (-(p - eis m).re / 2 + Real.sqrt 3 / 2 * (p - eis m).im) ^ 2
      = 3 / 4 * ‖p - eis m‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    linear_combination ((p - eis m).im ^ 2 / 4) * sqrt3_mul_self
  have key : ∀ s ∈ S, 1 / 2 < (((s.1 : ℤ) : ℝ) - ((s.2 : ℤ) : ℝ) / 2) * (p - eis m).re
      + ((s.2 : ℤ) : ℝ) * (Real.sqrt 3 / 2) * (p - eis m).im →
      ∃ s ∈ S, ‖p - eis (m + s)‖ < ‖p - eis m‖ := by
    intro s hs hlt
    refine ⟨s, hs, ?_⟩
    rw [eis_add, ← sub_sub]
    exact norm_sub_lt_of _ _ (norm_eis_of_mem_S hs) (by rw [re_mul_conj_eis]; exact hlt)
  rcases exists_gt_half _ _ (by rw [hq]; linarith) with h1 | h1 | h1 | h1 | h1 | h1
  · exact key (1, 0) (by simp [S]) (by push_cast; linarith)
  · exact key (-1, 0) (by simp [S]) (by push_cast; linarith)
  · exact key (0, 1) (by simp [S]) (by push_cast; linarith)
  · exact key (0, -1) (by simp [S]) (by push_cast; linarith)
  · exact key (1, 1) (by simp [S]) (by push_cast; linarith)
  · exact key (-1, -1) (by simp [S]) (by push_cast; linarith)

/-- There are finitely many lattice points in a disc. -/
theorem finite_eis_ball (p : ℂ) (R : ℝ) : {m : ℤ × ℤ | ‖p - eis m‖ ≤ R}.Finite := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, R + ‖p‖ ≤ N := exists_nat_ge _
  apply Set.Finite.subset ((Set.finite_Icc (-(2 * (N : ℤ))) (2 * N)).prod
    (Set.finite_Icc (-(2 * (N : ℤ))) (2 * N)))
  intro m hm
  have h1 : ‖eis m‖ ≤ N := by
    have := norm_sub_norm_le (eis m) p
    rw [norm_sub_rev] at this
    have hm' : ‖p - eis m‖ ≤ R := hm
    linarith
  have h2 : (qf m : ℝ) ≤ (N : ℝ) ^ 2 := by
    rw [← sq_norm_eis]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : qf m ≤ (N : ℤ) ^ 2 := by exact_mod_cast h2
  obtain ⟨ha, hb⟩ := abs_le_of_qf_le m N h3 (by positivity)
  rw [abs_le] at ha hb
  exact ⟨⟨ha.1, ha.2⟩, ⟨hb.1, hb.2⟩⟩

/-- **Lemma S2.2 (iii)** for the lattice `ℤ + ℤ ω`: every point of the plane is within `1/√3`
of a lattice point. -/
theorem exists_eis_near (p : ℂ) : ∃ m : ℤ × ℤ, ‖p - eis m‖ ^ 2 ≤ 1 / 3 := by
  have hfin := finite_eis_ball p ‖p‖
  have hne : {m : ℤ × ℤ | ‖p - eis m‖ ≤ ‖p‖}.Nonempty := ⟨0, by simp [eis_zero]⟩
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image _ (fun m ↦ ‖p - eis m‖) hfin hne
  refine ⟨m, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨s, -, hs⟩ := exists_step_closer p m hcon
  have hmem : m + s ∈ {m : ℤ × ℤ | ‖p - eis m‖ ≤ ‖p‖} := le_trans hs.le hm
  have := hmin (m + s) hmem
  linarith

end WTruncation
