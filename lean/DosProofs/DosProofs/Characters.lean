import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import DosProofs.Covariance

/-!
# Averages of characters over lattice balls (Lemma S2.2)

A lattice of the plane `ℂ` is `{m a + n b : m, n ∈ ℤ}` with `Im(ā b) ≠ 0`. A character of the
lattice is `m a + n b ↦ z^m w^n` with `‖z‖ = ‖w‖ = 1`; for `z = e^{iv·a}`, `w = e^{iv·b}` this is
`R ↦ e^{iv·R}`, and it is trivial (`z = w = 1`) exactly when `v` is in the reciprocal lattice.

* `norm_sub_one_mul_sum_le`: for a finite set `B ⊂ ℤ²` whose rows are intervals and whose second
  coordinates lie in `[-K, K]`, `‖z - 1‖ ‖∑_{(m,n) ∈ B} z^m w^n‖ ≤ 2 (2K + 1)`. This is the step
  of the proof in the manuscript: multiplying by `z = χ(a)` translates `B` by `a`, and the
  translate differs from `B` in at most two points per row.
* `latticeBall a b r`: the finite set of `(m, n)` with `‖m a + n b‖ < r` (`mem_latticeBall`).
* `norm_average_le`: the explicit bound `C₁/r + C₂/r²` for the average of a character with
  `z ≠ 1` over the lattice ball.
* `character_average_tendsto_zero`, `character_average_tendsto_one`: Lemma S2.2 for
  `R ↦ e^{iv·R}`, with `v` in the reciprocal lattice (`IsReciprocal`) or not.
-/

namespace DosProofs

open Finset

/-- One step in the first coordinate. -/
def stepFst (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + 1, p.2)

theorem stepFst_injective : Function.Injective stepFst := by
  intro p q h
  simp only [stepFst, Prod.mk.injEq] at h
  exact Prod.ext (by omega) h.2

theorem mem_image_stepFst (B : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    p ∈ B.image stepFst ↔ (p.1 - 1, p.2) ∈ B := by
  rw [mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    simp only [stepFst, add_sub_cancel_right]
    exact hq
  · intro h
    exact ⟨(p.1 - 1, p.2), h, by simp [stepFst]⟩

/-- If the rows of `B ⊂ ℤ²` are intervals and its second coordinates lie in `[-K, K]`, then
`‖z - 1‖ ‖∑_{(m,n) ∈ B} z^m w^n‖ ≤ 2 (2K + 1)` for `‖z‖ = ‖w‖ = 1`. -/
theorem norm_sub_one_mul_sum_le (B : Finset (ℤ × ℤ)) (K : ℕ)
    (hconv : ∀ n m₁ m₂ m : ℤ, m₁ ≤ m → m ≤ m₂ → (m₁, n) ∈ B → (m₂, n) ∈ B → (m, n) ∈ B)
    (hK : ∀ p ∈ B, p.2 ∈ Icc (-(K : ℤ)) K) (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖z - 1‖ * ‖∑ p ∈ B, z ^ p.1 * w ^ p.2‖ ≤ 2 * (2 * K + 1) := by
  classical
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz
  have hf1 : ∀ p : ℤ × ℤ, ‖z ^ p.1 * w ^ p.2‖ = 1 := by
    intro p
    rw [Complex.norm_mul, Complex.norm_zpow, Complex.norm_zpow, hz, hw, one_zpow, one_zpow, one_mul]
  have hmem := mem_image_stepFst B
  have hshift : z * ∑ p ∈ B, z ^ p.1 * w ^ p.2 = ∑ p ∈ B.image stepFst, z ^ p.1 * w ^ p.2 := by
    rw [sum_image (fun x _ y _ h ↦ stepFst_injective h), mul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    simp only [stepFst]
    rw [zpow_add₀ hz0, zpow_one]
    ring
  have hdiff : (z - 1) * ∑ p ∈ B, z ^ p.1 * w ^ p.2
      = ∑ p ∈ B.image stepFst \ B, z ^ p.1 * w ^ p.2 - ∑ p ∈ B \ B.image stepFst, z ^ p.1 * w ^ p.2 := by
    rw [sub_mul, one_mul, hshift, sum_sdiff_sub_sum_sdiff]
  have hIcc : #(Icc (-(K : ℤ)) K) = 2 * K + 1 := by
    rw [Int.card_Icc]; omega
  -- at most one point per row in each of the two differences
  have hcard1 : #(B \ B.image stepFst) ≤ 2 * K + 1 := by
    rw [← hIcc]
    refine card_le_card_of_injOn Prod.snd (fun p hp ↦ hK p (mem_sdiff.mp hp).1) ?_
    intro p hp q hq hpq
    have hp' := mem_sdiff.mp hp
    have hq' := mem_sdiff.mp hq
    simp only [mem_coe] at *
    have key : ∀ p q : ℤ × ℤ, p ∈ B → q ∈ B → q ∉ B.image stepFst → p.2 = q.2 → ¬ p.1 < q.1 := by
      intro p q hpB hqB hqe h2 hlt
      apply hqe
      rw [hmem]
      have hpB' : (p.1, q.2) ∈ B := by rw [← h2]; exact hpB
      exact hconv q.2 p.1 q.1 (q.1 - 1) (by omega) (by omega) hpB' hqB
    have h1 := key p q hp'.1 hq'.1 hq'.2 hpq
    have h2 := key q p hq'.1 hp'.1 hp'.2 hpq.symm
    exact Prod.ext (by omega) hpq
  have hcard2 : #(B.image stepFst \ B) ≤ 2 * K + 1 := by
    rw [← hIcc]
    refine card_le_card_of_injOn Prod.snd
      (fun p hp ↦ hK (p.1 - 1, p.2) ((hmem p).mp (mem_sdiff.mp hp).1)) ?_
    intro p hp q hq hpq
    have hp' := mem_sdiff.mp hp
    have hq' := mem_sdiff.mp hq
    simp only [mem_coe] at *
    have key : ∀ p q : ℤ × ℤ, (p.1 - 1, p.2) ∈ B → (q.1 - 1, q.2) ∈ B → p ∉ B → p.2 = q.2 →
        ¬ p.1 < q.1 := by
      intro p q hpB hqB hpn h2 hlt
      apply hpn
      have hqB' : (q.1 - 1, p.2) ∈ B := by rw [h2]; exact hqB
      exact hconv p.2 (p.1 - 1) (q.1 - 1) p.1 (by omega) (by omega) hpB hqB'
    have h1 := key p q ((hmem p).mp hp'.1) ((hmem q).mp hq'.1) hp'.2 hpq
    have h2 := key q p ((hmem q).mp hq'.1) ((hmem p).mp hp'.1) hq'.2 hpq.symm
    exact Prod.ext (by omega) hpq
  have hn1 : ‖∑ p ∈ B.image stepFst \ B, z ^ p.1 * w ^ p.2‖ ≤ 2 * K + 1 := by
    calc ‖∑ p ∈ B.image stepFst \ B, z ^ p.1 * w ^ p.2‖ ≤ ∑ p ∈ B.image stepFst \ B, ‖z ^ p.1 * w ^ p.2‖ :=
          norm_sum_le _ _
      _ = #(B.image stepFst \ B) := by
          rw [sum_congr rfl fun p _ ↦ hf1 p, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 2 * K + 1 := by exact_mod_cast hcard2
  have hn2 : ‖∑ p ∈ B \ B.image stepFst, z ^ p.1 * w ^ p.2‖ ≤ 2 * K + 1 := by
    calc ‖∑ p ∈ B \ B.image stepFst, z ^ p.1 * w ^ p.2‖ ≤ ∑ p ∈ B \ B.image stepFst, ‖z ^ p.1 * w ^ p.2‖ :=
          norm_sum_le _ _
      _ = #(B \ B.image stepFst) := by
          rw [sum_congr rfl fun p _ ↦ hf1 p, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 2 * K + 1 := by exact_mod_cast hcard1
  rw [← Complex.norm_mul, hdiff]
  calc _ ≤ ‖∑ p ∈ B.image stepFst \ B, z ^ p.1 * w ^ p.2‖ + ‖∑ p ∈ B \ B.image stepFst, z ^ p.1 * w ^ p.2‖ :=
        norm_sub_le _ _
    _ ≤ (2 * K + 1) + (2 * K + 1) := add_le_add hn1 hn2
    _ = 2 * (2 * K + 1) := by ring

open Complex Filter Topology

/-- The lattice point with integer coordinates `p` in the basis `a`, `b`. -/
noncomputable def pt (a b : ℂ) (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) * a + (p.2 : ℂ) * b

/-- The coordinate bound: all `(m, n)` with `‖m a + n b‖ < r` have `|m|, |n| ≤ boxSize a b r`. -/
noncomputable def boxSize (a b : ℂ) (r : ℝ) : ℕ :=
  ⌈r * (‖a‖ + ‖b‖) / |((starRingEnd ℂ) a * b).im|⌉₊

/-- The integer coordinates of the lattice points of norm less than `r`. -/
noncomputable def latticeBall (a b : ℂ) (r : ℝ) : Finset (ℤ × ℤ) :=
  ((Icc (-(boxSize a b r : ℤ)) (boxSize a b r)) ×ˢ (Icc (-(boxSize a b r : ℤ)) (boxSize a b r))).filter
    fun p ↦ ‖pt a b p‖ < r

theorem im_conj_mul_pt_fst (a b : ℂ) (p : ℤ × ℤ) :
    ((starRingEnd ℂ) a * pt a b p).im = p.2 * ((starRingEnd ℂ) a * b).im := by
  simp only [pt, mul_im, add_im, mul_re, add_re, conj_re, conj_im, intCast_re, intCast_im]
  ring

theorem im_conj_mul_pt_snd (a b : ℂ) (p : ℤ × ℤ) :
    ((starRingEnd ℂ) b * pt a b p).im = -(p.1 * ((starRingEnd ℂ) a * b).im) := by
  simp only [pt, mul_im, add_im, mul_re, add_re, conj_re, conj_im, intCast_re, intCast_im]
  ring

theorem norm_pos_of_im_ne_zero {a b : ℂ} (h : ((starRingEnd ℂ) a * b).im ≠ 0) : 0 < ‖a‖ := by
  rw [norm_pos_iff]
  rintro rfl
  simp at h

/-- A coordinate of a lattice point is bounded by its norm. -/
theorem abs_coord_le {a b : ℂ} (h : ((starRingEnd ℂ) a * b).im ≠ 0) (p : ℤ × ℤ) {r : ℝ}
    (hp : ‖pt a b p‖ < r) :
    |(p.1 : ℝ)| ≤ r * (‖a‖ + ‖b‖) / |((starRingEnd ℂ) a * b).im| ∧
      |(p.2 : ℝ)| ≤ r * (‖a‖ + ‖b‖) / |((starRingEnd ℂ) a * b).im| := by
  have hc : 0 < |((starRingEnd ℂ) a * b).im| := abs_pos.mpr h
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hp
  have h2 : |(p.2 : ℝ)| * |((starRingEnd ℂ) a * b).im| ≤ ‖a‖ * ‖pt a b p‖ := by
    rw [← abs_mul, ← im_conj_mul_pt_fst]
    calc |((starRingEnd ℂ) a * pt a b p).im| ≤ ‖(starRingEnd ℂ) a * pt a b p‖ := abs_im_le_norm _
      _ = ‖a‖ * ‖pt a b p‖ := by rw [Complex.norm_mul, norm_conj]
  have h1 : |(p.1 : ℝ)| * |((starRingEnd ℂ) a * b).im| ≤ ‖b‖ * ‖pt a b p‖ := by
    rw [← abs_mul, ← abs_neg, ← im_conj_mul_pt_snd]
    calc |((starRingEnd ℂ) b * pt a b p).im| ≤ ‖(starRingEnd ℂ) b * pt a b p‖ := abs_im_le_norm _
      _ = ‖b‖ * ‖pt a b p‖ := by rw [Complex.norm_mul, norm_conj]
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have hR := norm_nonneg (pt a b p)
  constructor
  · rw [le_div_iff₀ hc]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hp.le), mul_nonneg hb (sub_nonneg.mpr hp.le),
      mul_nonneg ha hr.le]
  · rw [le_div_iff₀ hc]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hp.le), mul_nonneg hb (sub_nonneg.mpr hp.le),
      mul_nonneg hb hr.le]

theorem mem_latticeBall {a b : ℂ} (h : ((starRingEnd ℂ) a * b).im ≠ 0) (r : ℝ) (p : ℤ × ℤ) :
    p ∈ latticeBall a b r ↔ ‖pt a b p‖ < r := by
  rw [latticeBall, mem_filter, mem_product, mem_Icc, mem_Icc]
  refine ⟨fun hp ↦ hp.2, fun hp ↦ ⟨?_, hp⟩⟩
  obtain ⟨h1, h2⟩ := abs_coord_le h p hp
  have hK : r * (‖a‖ + ‖b‖) / |((starRingEnd ℂ) a * b).im| ≤ (boxSize a b r : ℝ) := Nat.le_ceil _
  have h1' := abs_le.mp (h1.trans hK)
  have h2' := abs_le.mp (h2.trans hK)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact_mod_cast h1'.1
  · exact_mod_cast h1'.2
  · exact_mod_cast h2'.1
  · exact_mod_cast h2'.2

/-- The rows of the lattice ball are intervals, since the norm is convex. -/
theorem latticeBall_rows {a b : ℂ} (h : ((starRingEnd ℂ) a * b).im ≠ 0) (r : ℝ)
    (n m₁ m₂ m : ℤ) (h1 : m₁ ≤ m) (h2 : m ≤ m₂) (hm₁ : (m₁, n) ∈ latticeBall a b r)
    (hm₂ : (m₂, n) ∈ latticeBall a b r) : (m, n) ∈ latticeBall a b r := by
  rw [mem_latticeBall h] at hm₁ hm₂ ⊢
  rcases eq_or_lt_of_le (h1.trans h2) with heq | hlt
  · have : m = m₁ := by omega
    rw [this]; exact hm₁
  have hd : (0 : ℝ) < (m₂ : ℝ) - m₁ := by
    have : (m₁ : ℝ) < m₂ := by exact_mod_cast hlt
    linarith
  have hc1 : (0 : ℝ) ≤ (m₂ : ℝ) - m := by
    have : (m : ℝ) ≤ m₂ := by exact_mod_cast h2
    linarith
  have hc2 : (0 : ℝ) ≤ (m : ℝ) - m₁ := by
    have : (m₁ : ℝ) ≤ m := by exact_mod_cast h1
    linarith
  have hcomb : (((m₂ : ℝ) - m₁ : ℝ) : ℂ) * pt a b (m, n)
      = (((m₂ : ℝ) - m : ℝ) : ℂ) * pt a b (m₁, n) + (((m : ℝ) - m₁ : ℝ) : ℂ) * pt a b (m₂, n) := by
    simp only [pt]
    push_cast
    ring
  have hle : ((m₂ : ℝ) - m₁) * ‖pt a b (m, n)‖
      ≤ ((m₂ : ℝ) - m) * ‖pt a b (m₁, n)‖ + ((m : ℝ) - m₁) * ‖pt a b (m₂, n)‖ := by
    have := norm_add_le ((((m₂ : ℝ) - m : ℝ) : ℂ) * pt a b (m₁, n))
      ((((m : ℝ) - m₁ : ℝ) : ℂ) * pt a b (m₂, n))
    rw [← hcomb, Complex.norm_mul, Complex.norm_mul, Complex.norm_mul, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hd.le, Real.norm_of_nonneg hc1,
      Real.norm_of_nonneg hc2] at this
    exact this
  have hmax : max ‖pt a b (m₁, n)‖ ‖pt a b (m₂, n)‖ < r := max_lt hm₁ hm₂
  have hb1 : ((m₂ : ℝ) - m) * ‖pt a b (m₁, n)‖
      ≤ ((m₂ : ℝ) - m) * max ‖pt a b (m₁, n)‖ ‖pt a b (m₂, n)‖ :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hc1
  have hb2 : ((m : ℝ) - m₁) * ‖pt a b (m₂, n)‖
      ≤ ((m : ℝ) - m₁) * max ‖pt a b (m₁, n)‖ ‖pt a b (m₂, n)‖ :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hc2
  have hfin : ((m₂ : ℝ) - m₁) * ‖pt a b (m, n)‖ < ((m₂ : ℝ) - m₁) * r := by
    calc ((m₂ : ℝ) - m₁) * ‖pt a b (m, n)‖
        ≤ ((m₂ : ℝ) - m₁) * max ‖pt a b (m₁, n)‖ ‖pt a b (m₂, n)‖ := by linarith
      _ < ((m₂ : ℝ) - m₁) * r := mul_lt_mul_of_pos_left hmax hd
  exact lt_of_mul_lt_mul_left hfin hd.le

theorem latticeBall_snd (a b : ℂ) (r : ℝ) :
    ∀ p ∈ latticeBall a b r, p.2 ∈ Icc (-(boxSize a b r : ℤ)) (boxSize a b r) := by
  intro p hp
  rw [latticeBall, mem_filter, mem_product] at hp
  exact hp.1.2

/-- The lattice ball has at least `(r / (2 (‖a‖ + ‖b‖)))²` points. -/
theorem card_latticeBall_ge {a b : ℂ} (h : ((starRingEnd ℂ) a * b).im ≠ 0) {r : ℝ} (hr : 0 < r) :
    (r / (2 * (‖a‖ + ‖b‖))) ^ 2 ≤ (#(latticeBall a b r) : ℝ) := by
  have hs : 0 < ‖a‖ + ‖b‖ := add_pos_of_pos_of_nonneg (norm_pos_of_im_ne_zero h) (norm_nonneg b)
  have hq : 0 ≤ r / (2 * (‖a‖ + ‖b‖)) := by positivity
  set k : ℕ := ⌊r / (2 * (‖a‖ + ‖b‖))⌋₊ with hk
  have hkle : (k : ℝ) ≤ r / (2 * (‖a‖ + ‖b‖)) := Nat.floor_le hq
  have hklt : r / (2 * (‖a‖ + ‖b‖)) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsub : (Icc (-(k : ℤ)) k) ×ˢ (Icc (-(k : ℤ)) k) ⊆ latticeBall a b r := by
    intro p hp
    rw [mem_product, mem_Icc, mem_Icc] at hp
    rw [mem_latticeBall h]
    have h1 : |(p.1 : ℝ)| ≤ k := by
      rw [abs_le]; constructor
      · exact_mod_cast hp.1.1
      · exact_mod_cast hp.1.2
    have h2 : |(p.2 : ℝ)| ≤ k := by
      rw [abs_le]; constructor
      · exact_mod_cast hp.2.1
      · exact_mod_cast hp.2.2
    have hks : (k : ℝ) * (‖a‖ + ‖b‖) ≤ r / 2 := by
      rw [le_div_iff₀ (by positivity)] at hkle
      linarith
    calc ‖pt a b p‖ ≤ ‖(p.1 : ℂ) * a‖ + ‖(p.2 : ℂ) * b‖ := norm_add_le _ _
      _ = |(p.1 : ℝ)| * ‖a‖ + |(p.2 : ℝ)| * ‖b‖ := by
          rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_intCast, Complex.norm_intCast]
      _ ≤ (k : ℝ) * ‖a‖ + (k : ℝ) * ‖b‖ :=
          add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg a))
            (mul_le_mul_of_nonneg_right h2 (norm_nonneg b))
      _ ≤ r / 2 := by linarith
      _ < r := by linarith
  have hcard : #((Icc (-(k : ℤ)) k) ×ˢ (Icc (-(k : ℤ)) k)) = (2 * k + 1) * (2 * k + 1) := by
    rw [card_product, Int.card_Icc]
    have : ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 := by omega
    rw [this]
  have hle := card_le_card hsub
  rw [hcard] at hle
  have hle' : ((2 * k + 1) * (2 * k + 1) : ℝ) ≤ (#(latticeBall a b r) : ℝ) := by exact_mod_cast hle
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hpow : (r / (2 * (‖a‖ + ‖b‖))) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hq hklt.le 2
  have hsq : ((k : ℝ) + 1) ^ 2 ≤ (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1) := by nlinarith
  exact hpow.trans (hsq.trans hle')

/-- Explicit bound for the average of a character with `z ≠ 1` over the lattice ball. -/
theorem norm_average_le {a b : ℂ} (h : ((starRingEnd ℂ) a * b).im ≠ 0) {z w : ℂ} (hz : ‖z‖ = 1)
    (hw : ‖w‖ = 1) (hz1 : z ≠ 1) {r : ℝ} (hr : 0 < r) :
    ‖(∑ p ∈ latticeBall a b r, z ^ p.1 * w ^ p.2) / (#(latticeBall a b r) : ℂ)‖
      ≤ 16 * (‖a‖ + ‖b‖) ^ 3 / (|((starRingEnd ℂ) a * b).im| * ‖z - 1‖) / r
        + 24 * (‖a‖ + ‖b‖) ^ 2 / ‖z - 1‖ / r ^ 2 := by
  have hc : 0 < |((starRingEnd ℂ) a * b).im| := abs_pos.mpr h
  have hs : 0 < ‖a‖ + ‖b‖ := add_pos_of_pos_of_nonneg (norm_pos_of_im_ne_zero h) (norm_nonneg b)
  have hd : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
  have hmain := norm_sub_one_mul_sum_le (latticeBall a b r) (boxSize a b r)
    (latticeBall_rows h r) (latticeBall_snd a b r) z w hz hw
  have hKlt : (boxSize a b r : ℝ) < r * (‖a‖ + ‖b‖) / |((starRingEnd ℂ) a * b).im| + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hN := card_latticeBall_ge h hr
  have hNpos : (0 : ℝ) < #(latticeBall a b r) := lt_of_lt_of_le (by positivity) hN
  have hS : ‖∑ p ∈ latticeBall a b r, z ^ p.1 * w ^ p.2‖
      ≤ (4 * (r * (‖a‖ + ‖b‖) / |((starRingEnd ℂ) a * b).im|) + 6) / ‖z - 1‖ := by
    rw [le_div_iff₀ hd]
    linarith
  have hid : (16 * (‖a‖ + ‖b‖) ^ 3 / (|((starRingEnd ℂ) a * b).im| * ‖z - 1‖) / r
        + 24 * (‖a‖ + ‖b‖) ^ 2 / ‖z - 1‖ / r ^ 2) * (r / (2 * (‖a‖ + ‖b‖))) ^ 2
      = (4 * (r * (‖a‖ + ‖b‖) / |((starRingEnd ℂ) a * b).im|) + 6) / ‖z - 1‖ := by
    field_simp
    ring
  have hnn : 0 ≤ 16 * (‖a‖ + ‖b‖) ^ 3 / (|((starRingEnd ℂ) a * b).im| * ‖z - 1‖) / r
        + 24 * (‖a‖ + ‖b‖) ^ 2 / ‖z - 1‖ / r ^ 2 := by positivity
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hNpos]
  calc ‖∑ p ∈ latticeBall a b r, z ^ p.1 * w ^ p.2‖
      ≤ (4 * (r * (‖a‖ + ‖b‖) / |((starRingEnd ℂ) a * b).im|) + 6) / ‖z - 1‖ := hS
    _ = _ := hid.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hN hnn

/-- The average over the lattice ball of a character with `z ≠ 1` tends to `0`. -/
theorem average_tendsto_zero_of_fst {a b : ℂ} (h : ((starRingEnd ℂ) a * b).im ≠ 0) {z w : ℂ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hz1 : z ≠ 1) :
    Tendsto (fun r : ℝ ↦ (∑ p ∈ latticeBall a b r, z ^ p.1 * w ^ p.2) / (#(latticeBall a b r) : ℂ))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦
    norm_average_le h hz hw hz1 hr) ?_
  have h1 : Tendsto (fun r : ℝ ↦
      16 * (‖a‖ + ‖b‖) ^ 3 / (|((starRingEnd ℂ) a * b).im| * ‖z - 1‖) / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun r : ℝ ↦ 24 * (‖a‖ + ‖b‖) ^ 2 / ‖z - 1‖ / r ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  simpa using h1.add h2

theorem im_conj_swap (a b : ℂ) : ((starRingEnd ℂ) b * a).im = -((starRingEnd ℂ) a * b).im := by
  simp only [mul_im, conj_re, conj_im]
  ring

theorem pt_swap (a b : ℂ) (p : ℤ × ℤ) : pt b a p.swap = pt a b p := by
  simp only [pt, Prod.fst_swap, Prod.snd_swap]
  ring

theorem swap_mem_latticeBall {a b : ℂ} (h : ((starRingEnd ℂ) a * b).im ≠ 0) (r : ℝ) (p : ℤ × ℤ) :
    p.swap ∈ latticeBall b a r ↔ p ∈ latticeBall a b r := by
  have h' : ((starRingEnd ℂ) b * a).im ≠ 0 := by rw [im_conj_swap]; exact neg_ne_zero.mpr h
  rw [mem_latticeBall h', mem_latticeBall h, pt_swap]

/-- The average over the lattice ball of a non-trivial character tends to `0`. -/
theorem average_tendsto_zero {a b : ℂ} (h : ((starRingEnd ℂ) a * b).im ≠ 0) {z w : ℂ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hne : z ≠ 1 ∨ w ≠ 1) :
    Tendsto (fun r : ℝ ↦ (∑ p ∈ latticeBall a b r, z ^ p.1 * w ^ p.2) / (#(latticeBall a b r) : ℂ))
      atTop (𝓝 0) := by
  rcases hne with hz1 | hw1
  · exact average_tendsto_zero_of_fst h hz hw hz1
  · have h' : ((starRingEnd ℂ) b * a).im ≠ 0 := by rw [im_conj_swap]; exact neg_ne_zero.mpr h
    refine (average_tendsto_zero_of_fst h' hw hz hw1).congr fun r ↦ ?_
    have hsum : ∑ p ∈ latticeBall b a r, w ^ p.1 * z ^ p.2
        = ∑ p ∈ latticeBall a b r, z ^ p.1 * w ^ p.2 :=
      sum_nbij' Prod.swap Prod.swap
        (fun p hp ↦ (swap_mem_latticeBall h r p.swap).mp (by simpa using hp))
        (fun p hp ↦ (swap_mem_latticeBall h r p).mpr hp)
        (fun p _ ↦ Prod.swap_swap p) (fun p _ ↦ Prod.swap_swap p)
        (fun p _ ↦ by simp only [Prod.fst_swap, Prod.snd_swap]; ring)
    have hcard : #(latticeBall b a r) = #(latticeBall a b r) :=
      card_nbij' Prod.swap Prod.swap
        (fun p hp ↦ (swap_mem_latticeBall h r p.swap).mp (by simpa using hp))
        (fun p hp ↦ (swap_mem_latticeBall h r p).mpr hp)
        (fun p _ ↦ Prod.swap_swap p) (fun p _ ↦ Prod.swap_swap p)
    rw [hsum, hcard]

/-- `v` is in the reciprocal lattice of the lattice spanned by `a`, `b`:
`v · R ∈ 2π ℤ` for every lattice point `R`. -/
def IsReciprocal (a b v : ℂ) : Prop :=
  ∀ p : ℤ × ℤ, ∃ k : ℤ, dot v (pt a b p) = 2 * Real.pi * k

theorem dot_pt (a b v : ℂ) (p : ℤ × ℤ) :
    dot v (pt a b p) = p.1 * dot v a + p.2 * dot v b := by
  simp only [dot, pt, add_re, add_im, mul_re, mul_im, intCast_re, intCast_im]
  ring

theorem exp_dot_pt (a b v : ℂ) (p : ℤ × ℤ) :
    exp (I * (dot v (pt a b p) : ℝ)) = exp (I * (dot v a : ℝ)) ^ p.1 * exp (I * (dot v b : ℝ)) ^ p.2 := by
  rw [dot_pt, ← exp_int_mul, ← exp_int_mul, ← exp_add]
  congr 1
  push_cast
  ring

theorem exp_I_mul_eq_one_iff (t : ℝ) : exp (I * (t : ℂ)) = 1 ↔ ∃ k : ℤ, t = 2 * Real.pi * k := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : (t : ℂ) = ((2 * Real.pi * n : ℝ) : ℂ) := by
      have hI : I * (t : ℂ) = I * ((2 * Real.pi * n : ℝ) : ℂ) := by
        rw [hn]; push_cast; ring
      exact mul_left_cancel₀ I_ne_zero hI
    exact_mod_cast h2
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk]; push_cast; ring⟩

theorem norm_exp_I_mul (t : ℝ) : ‖exp (I * (t : ℂ))‖ = 1 := by
  rw [mul_comm]; exact norm_exp_ofReal_mul_I t

theorem isReciprocal_iff (a b v : ℂ) :
    IsReciprocal a b v ↔ exp (I * (dot v a : ℝ)) = 1 ∧ exp (I * (dot v b : ℝ)) = 1 := by
  constructor
  · intro hv
    constructor
    · have := hv (1, 0)
      rw [← exp_I_mul_eq_one_iff] at this
      simpa [pt] using this
    · have := hv (0, 1)
      rw [← exp_I_mul_eq_one_iff] at this
      simpa [pt] using this
  · rintro ⟨h1, h2⟩ p
    rw [← exp_I_mul_eq_one_iff, exp_dot_pt, h1, h2, one_zpow, one_zpow, one_mul]

/-- **Lemma S2.2, second case.** If `v` is not in the reciprocal lattice, the average of
`e^{iv·R}` over the lattice points of norm less than `r` tends to `0` as `r → ∞`. -/
theorem character_average_tendsto_zero {a b : ℂ} (h : ((starRingEnd ℂ) a * b).im ≠ 0) {v : ℂ}
    (hv : ¬ IsReciprocal a b v) :
    Tendsto (fun r : ℝ ↦ (∑ p ∈ latticeBall a b r, exp (I * (dot v (pt a b p) : ℝ)))
      / (#(latticeBall a b r) : ℂ)) atTop (𝓝 0) := by
  rw [isReciprocal_iff, not_and_or] at hv
  refine (average_tendsto_zero h (norm_exp_I_mul _) (norm_exp_I_mul _) hv).congr fun r ↦ ?_
  rw [sum_congr rfl fun p _ ↦ (exp_dot_pt a b v p).symm]

/-- **Lemma S2.2, first case.** If `v` is in the reciprocal lattice, the average of `e^{iv·R}`
over the lattice points of norm less than `r` tends to `1` as `r → ∞` (it equals `1` for
`r > 0`). -/
theorem character_average_tendsto_one {a b : ℂ} (h : ((starRingEnd ℂ) a * b).im ≠ 0) {v : ℂ}
    (hv : IsReciprocal a b v) :
    Tendsto (fun r : ℝ ↦ (∑ p ∈ latticeBall a b r, exp (I * (dot v (pt a b p) : ℝ)))
      / (#(latticeBall a b r) : ℂ)) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
  have hterm : ∀ p ∈ latticeBall a b r, exp (I * (dot v (pt a b p) : ℝ)) = 1 :=
    fun p _ ↦ (exp_I_mul_eq_one_iff _).mpr (hv p)
  have hmem : ((0 : ℤ), (0 : ℤ)) ∈ latticeBall a b r := by
    rw [mem_latticeBall h]
    simpa [pt] using hr
  have hcard : (#(latticeBall a b r) : ℂ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨_, hmem⟩).ne'
  beta_reduce
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_one, div_self hcard]

end DosProofs
