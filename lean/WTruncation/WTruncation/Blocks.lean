import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Block resolvent identities and the decay along a chain of rings (Steps 6 and 7)

The setting is a ring `A` (later: bounded operators on `ℓ²(Ω*)`), an element `a` (later `z - H`),
and idempotents `P 0, P 1, …` that are pairwise orthogonal (later: the projections onto the
rings `U_m`).

* `IsCornerInv e a r` says that `r` is the inverse of the compression `e * a * e` in the corner
  `e A e`.  For `a = z - H` it is the resolvent of the restriction of `H` to the range of `e`,
  the operators `R_{m:m'}` of the proof.
* `corner_offdiag_right`, `corner_offdiag_left`, `corner_diag` are the block formulas for a
  splitting `e = p + p'` (the Banachiewicz formula of the proof).
* `chain_up_right`, `chain_up_left` are the product formula of Step 6 as a norm bound, and
  `step6_bound` is the bound of Step 6.
* `chain_down_left`, `chain_down_right` and `step7_bound` are the same for Step 7.
-/

namespace WTruncation

section Corner

variable {A : Type*} [Ring A]

/-- `r` is the inverse of `e * a * e` in the corner `e A e`. -/
structure IsCornerInv (e a r : A) : Prop where
  e_mul : e * r = r
  mul_e : r * e = r
  inv_mul : r * (e * a * e) = e
  mul_inv : e * a * e * r = e

variable {e a R r r' p p' f x y u v : A}

theorem IsCornerInv.inv_mul' (h : IsCornerInv e a r) : r * a * e = e := by
  calc r * a * e = r * e * a * e := by rw [h.mul_e]
    _ = r * (e * a * e) := by noncomm_ring
    _ = e := h.inv_mul

theorem IsCornerInv.mul_inv' (h : IsCornerInv e a r) : e * a * r = e := by
  calc e * a * r = e * a * (e * r) := by rw [h.e_mul]
    _ = e * a * e * r := by noncomm_ring
    _ = e := h.mul_inv

theorem IsCornerInv.inv_mul_of_le (h : IsCornerInv e a r) (hf : e * f = f) : r * a * f = f := by
  calc r * a * f = r * a * (e * f) := by rw [hf]
    _ = r * a * e * f := by noncomm_ring
    _ = f := by rw [h.inv_mul', hf]

theorem IsCornerInv.mul_inv_of_le (h : IsCornerInv e a r) (hf : f * e = f) : f * a * r = f := by
  calc f * a * r = f * e * a * r := by rw [hf]
    _ = f * (e * a * r) := by noncomm_ring
    _ = f := by rw [h.mul_inv', hf]

/-- Off-diagonal block, first form: `p R p' = -(p R p)(p a p') r'`. -/
theorem corner_offdiag_right (hp : p * p = p) (hp' : p' * p' = p') (hpp' : p * p' = 0)
    (hR : IsCornerInv (p + p') a R) (hr' : IsCornerInv p' a r') :
    p * R * p' = -(p * R * p * (p * a * p') * r') := by
  have h1 : R * a * p' = p' := hR.inv_mul_of_le (by rw [add_mul, hpp', hp', zero_add])
  have h2 : p * R * p * a * p' + p * R * p' * a * p' = 0 := by
    calc p * R * p * a * p' + p * R * p' * a * p' = p * (R * (p + p')) * a * p' := by noncomm_ring
      _ = p * (R * a * p') := by rw [hR.mul_e]; noncomm_ring
      _ = 0 := by rw [h1, hpp']
  have h3 : p * R * p' * a * p' * r' = p * R * p' := by
    calc p * R * p' * a * p' * r' = p * R * (p' * a * p' * r') := by noncomm_ring
      _ = p * R * p' := by rw [hr'.mul_inv]
  have h4 : p * R * p * (p * a * p') * r' = p * R * p * a * p' * r' := by
    calc p * R * p * (p * a * p') * r' = p * R * (p * p) * a * p' * r' := by noncomm_ring
      _ = p * R * p * a * p' * r' := by rw [hp]
  rw [h4, eq_neg_iff_add_eq_zero]
  calc p * R * p' + p * R * p * a * p' * r'
      = p * R * p' * a * p' * r' + p * R * p * a * p' * r' := by rw [h3]
    _ = (p * R * p * a * p' + p * R * p' * a * p') * r' := by noncomm_ring
    _ = 0 := by rw [h2, zero_mul]

/-- Off-diagonal block, second form: `p' R p = -r' (p' a p)(p R p)`. -/
theorem corner_offdiag_left (hp : p * p = p) (hp' : p' * p' = p') (hp'p : p' * p = 0)
    (hR : IsCornerInv (p + p') a R) (hr' : IsCornerInv p' a r') :
    p' * R * p = -(r' * (p' * a * p) * (p * R * p)) := by
  have h1 : p' * a * R = p' := hR.mul_inv_of_le (by rw [mul_add, hp'p, hp', zero_add])
  have h2 : p' * a * p * R * p + p' * a * p' * R * p = 0 := by
    calc p' * a * p * R * p + p' * a * p' * R * p = p' * a * ((p + p') * R) * p := by noncomm_ring
      _ = p' * a * R * p := by rw [hR.e_mul]
      _ = 0 := by rw [h1, hp'p]
  have h3 : r' * (p' * a * p' * R * p) = p' * R * p := by
    calc r' * (p' * a * p' * R * p) = r' * (p' * a * p') * (R * p) := by noncomm_ring
      _ = p' * (R * p) := by rw [hr'.inv_mul]
      _ = p' * R * p := by rw [mul_assoc]
  have h4 : r' * (p' * a * p) * (p * R * p) = r' * (p' * a * p * R * p) := by
    calc r' * (p' * a * p) * (p * R * p) = r' * (p' * a * (p * p) * R * p) := by noncomm_ring
      _ = r' * (p' * a * p * R * p) := by rw [hp]
  rw [h4, eq_neg_iff_add_eq_zero]
  calc p' * R * p + r' * (p' * a * p * R * p)
      = r' * (p' * a * p' * R * p) + r' * (p' * a * p * R * p) := by rw [h3]
    _ = r' * (p' * a * p * R * p + p' * a * p' * R * p) := by noncomm_ring
    _ = 0 := by rw [h2, mul_zero]

/-- Diagonal block (Banachiewicz formula): `p R p - r = r (p a p')(p' R p')(p' a p) r`. -/
theorem corner_diag (hp : p * p = p) (hp' : p' * p' = p') (hpp' : p * p' = 0) (hp'p : p' * p = 0)
    (hR : IsCornerInv (p + p') a R) (hr : IsCornerInv p a r) :
    p * R * p - r = r * (p * a * p') * (p' * R * p') * (p' * a * p) * r := by
  have hb : p' * R * p = -(p' * R * p' * (p' * a * p) * r) :=
    corner_offdiag_right hp' hp hp'p (by rwa [add_comm]) hr
  have h1 : p * a * R = p := hR.mul_inv_of_le (by rw [mul_add, hp, hpp', add_zero])
  have h2 : p * a * p * R * p + p * a * p' * R * p = p := by
    calc p * a * p * R * p + p * a * p' * R * p = p * a * ((p + p') * R) * p := by noncomm_ring
      _ = p * a * R * p := by rw [hR.e_mul]
      _ = p := by rw [h1, hp]
  have h3 : r * (p * a * p * R * p) = p * R * p := by
    calc r * (p * a * p * R * p) = r * (p * a * p) * (R * p) := by noncomm_ring
      _ = p * (R * p) := by rw [hr.inv_mul]
      _ = p * R * p := by rw [mul_assoc]
  have h4 : p * R * p + r * (p * a * p' * R * p) = r := by
    calc p * R * p + r * (p * a * p' * R * p)
        = r * (p * a * p * R * p) + r * (p * a * p' * R * p) := by rw [h3]
      _ = r * (p * a * p * R * p + p * a * p' * R * p) := by noncomm_ring
      _ = r := by rw [h2, hr.mul_e]
  have h5 : r * (p * a * p' * R * p) = -(r * (p * a * p') * (p' * R * p') * (p' * a * p) * r) := by
    calc r * (p * a * p' * R * p) = r * (p * a * (p' * p') * R * p) := by rw [hp']
      _ = r * (p * a * p') * (p' * R * p) := by noncomm_ring
      _ = r * (p * a * p') * (-(p' * R * p' * (p' * a * p) * r)) := by rw [hb]
      _ = -(r * (p * a * p') * (p' * R * p') * (p' * a * p) * r) := by noncomm_ring
  calc p * R * p - r = p * R * p - (p * R * p + r * (p * a * p' * R * p)) := by rw [h4]
    _ = -(r * (p * a * p' * R * p)) := by abel
    _ = r * (p * a * p') * (p' * R * p') * (p' * a * p) * r := by rw [h5, neg_neg]

/-- `corner_offdiag_right` between sub-blocks `x ≤ p`, `y ≤ p'`, when `p a p' = u a v`. -/
theorem offdiag_right_gen (hp : p * p = p) (hp' : p' * p' = p') (hpp' : p * p' = 0)
    (hR : IsCornerInv (p + p') a R) (hr' : IsCornerInv p' a r')
    (hx : x * p = x) (hy : p' * y = y) (hu : p * u = u) (huu : u * u = u) (hvv : v * v = v)
    (hb : p * a * p' = u * a * v) :
    x * R * y = -(x * R * u * (u * a * v) * (v * r' * y)) := by
  have key := corner_offdiag_right hp hp' hpp' hR hr'
  calc x * R * y = x * p * R * (p' * y) := by rw [hx, hy]
    _ = x * (p * R * p') * y := by noncomm_ring
    _ = x * (-(p * R * p * (u * a * v) * r')) * y := by rw [key, hb]
    _ = -(x * p * R * (p * u) * a * v * r' * y) := by noncomm_ring
    _ = -(x * R * (u * u) * a * (v * v) * r' * y) := by rw [hx, hu, huu, hvv]
    _ = -(x * R * u * (u * a * v) * (v * r' * y)) := by noncomm_ring

/-- `corner_offdiag_left` between sub-blocks `y ≤ p'`, `x ≤ p`, when `p' a p = v a u`. -/
theorem offdiag_left_gen (hp : p * p = p) (hp' : p' * p' = p') (hp'p : p' * p = 0)
    (hR : IsCornerInv (p + p') a R) (hr' : IsCornerInv p' a r')
    (hx : p * x = x) (hy : y * p' = y) (hu : u * p = u) (huu : u * u = u) (hvv : v * v = v)
    (hb : p' * a * p = v * a * u) :
    y * R * x = -(y * r' * v * (v * a * u) * (u * R * x)) := by
  have key := corner_offdiag_left hp hp' hp'p hR hr'
  calc y * R * x = y * p' * R * (p * x) := by rw [hx, hy]
    _ = y * (p' * R * p) * x := by noncomm_ring
    _ = y * (-(r' * (v * a * u) * (p * R * p))) * x := by rw [key, hb]
    _ = -(y * r' * v * a * (u * p) * R * (p * x)) := by noncomm_ring
    _ = -(y * r' * (v * v) * a * (u * u) * R * x) := by rw [hx, hu, huu, hvv]
    _ = -(y * r' * v * (v * a * u) * (u * R * x)) := by noncomm_ring

/-- `corner_diag` on a sub-block `x ≤ p`, when `p a p' = u a v` and `p' a p = v a u`. -/
theorem diag_gen (hp : p * p = p) (hp' : p' * p' = p') (hpp' : p * p' = 0) (hp'p : p' * p = 0)
    (hR : IsCornerInv (p + p') a R) (hr : IsCornerInv p a r)
    (hx1 : x * p = x) (hx2 : p * x = x) (huu : u * u = u) (hvv : v * v = v)
    (hv1 : v * p' = v) (hv2 : p' * v = v)
    (hb1 : p * a * p' = u * a * v) (hb2 : p' * a * p = v * a * u) :
    x * R * x - x * r * x =
      x * r * u * (u * a * v) * (v * R * v) * (v * a * u) * (u * r * x) := by
  have key := corner_diag hp hp' hpp' hp'p hR hr
  calc x * R * x - x * r * x = x * p * R * (p * x) - x * r * x := by rw [hx1, hx2]
    _ = x * (p * R * p - r) * x := by noncomm_ring
    _ = x * (r * (u * a * v) * (p' * R * p') * (v * a * u) * r) * x := by rw [key, hb1, hb2]
    _ = x * r * u * a * (v * p') * R * (p' * v) * a * u * r * x := by noncomm_ring
    _ = x * r * (u * u) * a * (v * v) * R * (v * v) * a * (u * u) * r * x := by
      rw [hv1, hv2, huu, hvv]
    _ = x * r * u * (u * a * v) * (v * R * v) * (v * a * u) * (u * r * x) := by noncomm_ring

end Corner

section Family

open Finset

variable {A : Type*} [Ring A]

/-- A family of pairwise orthogonal idempotents. -/
structure IsOrthIdem (P : ℕ → A) : Prop where
  idem : ∀ i, P i * P i = P i
  orth : ∀ i j, i ≠ j → P i * P j = 0

/-- The sum of the idempotents `P i` with `i ∈ s`. -/
def blk (P : ℕ → A) (s : Finset ℕ) : A := ∑ i ∈ s, P i

/-- The sum of the idempotents `P i` with `lo ≤ i < hi`. -/
abbrev seg (P : ℕ → A) (lo hi : ℕ) : A := blk P (Ico lo hi)

variable {P : ℕ → A} {s t : Finset ℕ} {i i0 : ℕ} {y a : A}

theorem blk_mul_eq_zero (h : ∀ i ∈ s, P i * y = 0) : blk P s * y = 0 := by
  rw [blk, Finset.sum_mul]
  exact Finset.sum_eq_zero h

theorem mul_blk_eq_zero (h : ∀ i ∈ s, y * P i = 0) : y * blk P s = 0 := by
  rw [blk, Finset.mul_sum]
  exact Finset.sum_eq_zero h

theorem blk_mul_eq_single (hi0 : i0 ∈ s) (h : ∀ i ∈ s, i ≠ i0 → P i * y = 0) :
    blk P s * y = P i0 * y := by
  rw [blk, Finset.sum_mul]
  exact Finset.sum_eq_single i0 h (fun h' ↦ absurd hi0 h')

theorem mul_blk_eq_single (hi0 : i0 ∈ s) (h : ∀ i ∈ s, i ≠ i0 → y * P i = 0) :
    y * blk P s = y * P i0 := by
  rw [blk, Finset.mul_sum]
  exact Finset.sum_eq_single i0 h (fun h' ↦ absurd hi0 h')

theorem P_mul_blk (hP : IsOrthIdem P) (hi : i ∈ s) : P i * blk P s = P i := by
  rw [mul_blk_eq_single hi (fun j _ hj ↦ hP.orth i j (Ne.symm hj)), hP.idem]

theorem blk_mul_P (hP : IsOrthIdem P) (hi : i ∈ s) : blk P s * P i = P i := by
  rw [blk_mul_eq_single hi (fun j _ hj ↦ hP.orth j i hj), hP.idem]

theorem P_mul_blk_of_notMem (hP : IsOrthIdem P) (hi : i ∉ s) : P i * blk P s = 0 :=
  mul_blk_eq_zero fun j hj ↦ hP.orth i j (fun e ↦ hi (e ▸ hj))

theorem blk_mul_P_of_notMem (hP : IsOrthIdem P) (hi : i ∉ s) : blk P s * P i = 0 :=
  blk_mul_eq_zero fun j hj ↦ hP.orth j i (fun e ↦ hi (e ▸ hj))

theorem blk_idem (hP : IsOrthIdem P) : blk P s * blk P s = blk P s := by
  conv_lhs => rw [blk, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi ↦ P_mul_blk hP hi

theorem blk_mul_blk_of_disjoint (hP : IsOrthIdem P) (h : Disjoint s t) :
    blk P s * blk P t = 0 :=
  blk_mul_eq_zero fun _ hi ↦ P_mul_blk_of_notMem hP (Finset.disjoint_left.mp h hi)

theorem seg_add_seg {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    seg P lo mid + seg P mid hi = seg P lo hi :=
  Finset.sum_Ico_consecutive P h1 h2

theorem P_add_seg {lo hi : ℕ} (h : lo < hi) : P lo + seg P (lo + 1) hi = seg P lo hi :=
  (Finset.sum_eq_sum_Ico_succ_bot h P).symm

/-- `blk s * a * blk t` reduces to one term if all other blocks of `a` vanish. -/
theorem blk_mul_mul_blk {j0 : ℕ} (hi0 : i0 ∈ s) (hj0 : j0 ∈ t)
    (h : ∀ i ∈ s, ∀ j ∈ t, ¬(i = i0 ∧ j = j0) → P i * a * P j = 0) :
    blk P s * a * blk P t = P i0 * a * P j0 := by
  rw [mul_assoc, blk_mul_eq_single hi0, ← mul_assoc]
  · exact mul_blk_eq_single hj0 fun j hj hne ↦ h i0 hi0 j hj (fun e ↦ hne e.2)
  · intro i hi hne
    rw [← mul_assoc]
    exact mul_blk_eq_zero fun j hj ↦ h i hi j hj (fun e ↦ hne e.1)

end Family

section Chain

open Finset

variable {A : Type*} [NormedRing A]

theorem norm_mul_le_mul {x y : A} {b c : ℝ} (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ c) : ‖x * y‖ ≤ b * c :=
  (norm_mul_le x y).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

/-- A chain of rings `P 0, …, P n` for the element `a`: pairwise orthogonal idempotents of norm at
most one, `a` joins only neighbouring rings, the blocks of `a` between neighbouring rings have
norm at most `h`, `r m` is the resolvent of the restriction to the rings `m, …, n`, with norm at
most `1 / g` for `m ≥ 1` (the gap outside the core) and at most `c0` for `m = 0`. -/
structure IsChain (P : ℕ → A) (a : A) (r : ℕ → A) (n : ℕ) (h g c0 : ℝ) : Prop where
  orth : IsOrthIdem P
  band : ∀ i j, i + 1 < j → j ≤ n → P i * a * P j = 0 ∧ P j * a * P i = 0
  inv : ∀ m ≤ n, IsCornerInv (seg P m (n + 1)) a (r m)
  g_pos : 0 < g
  norm_P : ∀ i ≤ n, ‖P i‖ ≤ 1
  norm_r : ∀ m, 1 ≤ m → m ≤ n → ‖r m‖ ≤ 1 / g
  norm_r0 : ‖r 0‖ ≤ c0
  norm_a : ∀ i < n, ‖P i * a * P (i + 1)‖ ≤ h ∧ ‖P (i + 1) * a * P i‖ ≤ h

variable {P : ℕ → A} {a : A} {r : ℕ → A} {n : ℕ} {h g c0 : ℝ}

theorem IsChain.norm_PrP (hc : IsChain P a r n h g c0) {i j m : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (hm1 : 1 ≤ m) (hm : m ≤ n) : ‖P i * r m * P j‖ ≤ 1 / g := by
  have := norm_mul_le_mul (norm_mul_le_mul (hc.norm_P i hi) (hc.norm_r m hm1 hm)) (hc.norm_P j hj)
  rwa [one_mul, mul_one] at this

theorem IsChain.norm_PrP0 (hc : IsChain P a r n h g c0) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    ‖P i * r 0 * P j‖ ≤ c0 := by
  have := norm_mul_le_mul (norm_mul_le_mul (hc.norm_P i hi) hc.norm_r0) (hc.norm_P j hj)
  rwa [one_mul, mul_one] at this

/-- Step 6, product formula: the block of `r 0` from ring `k` to ring `k + d` decays like
`(h / g) ^ d`. -/
theorem IsChain.chain_up_right (hc : IsChain P a r n h g c0) (k : ℕ) :
    ∀ d, k + d ≤ n → ‖P k * r 0 * P (k + d)‖ ≤ c0 * (h / g) ^ d := by
  intro d
  induction d with
  | zero =>
    intro hk
    simpa using hc.norm_PrP0 hk hk
  | succ d ih =>
    intro hkd
    rw [← Nat.add_assoc] at hkd ⊢
    have ih' := ih (by omega)
    have hR : IsCornerInv (seg P 0 (k + d + 1) + seg P (k + d + 1) (n + 1)) a (r 0) := by
      rw [seg_add_seg (Nat.zero_le _) (by omega)]
      exact hc.inv 0 (Nat.zero_le _)
    have id := offdiag_right_gen (x := P k) (y := P (k + d + 1)) (u := P (k + d))
      (v := P (k + d + 1)) (blk_idem hc.orth) (blk_idem hc.orth)
      (blk_mul_blk_of_disjoint hc.orth (Finset.Ico_disjoint_Ico_consecutive 0 (k + d + 1) (n + 1)))
      hR (hc.inv (k + d + 1) hkd)
      (P_mul_blk hc.orth (by rw [Finset.mem_Ico]; omega))
      (blk_mul_P hc.orth (by rw [Finset.mem_Ico]; omega))
      (blk_mul_P hc.orth (by rw [Finset.mem_Ico]; omega))
      (hc.orth.idem _) (hc.orth.idem _)
      (blk_mul_mul_blk (by rw [Finset.mem_Ico]; omega) (by rw [Finset.mem_Ico]; omega)
        (fun i hi j hj hne ↦ by
          rw [Finset.mem_Ico] at hi hj
          exact (hc.band i j (by omega) (by omega)).1))
    rw [id, norm_neg]
    have := norm_mul_le_mul (norm_mul_le_mul ih' (hc.norm_a (k + d) (by omega)).1)
      (hc.norm_PrP hkd hkd (by omega) hkd)
    calc _ ≤ c0 * (h / g) ^ d * h * (1 / g) := this
      _ = c0 * (h / g) ^ (d + 1) := by rw [pow_succ]; ring

/-- Step 6, product formula, the other side. -/
theorem IsChain.chain_up_left (hc : IsChain P a r n h g c0) (k : ℕ) :
    ∀ d, k + d ≤ n → ‖P (k + d) * r 0 * P k‖ ≤ c0 * (h / g) ^ d := by
  intro d
  induction d with
  | zero =>
    intro hk
    simpa using hc.norm_PrP0 hk hk
  | succ d ih =>
    intro hkd
    rw [← Nat.add_assoc] at hkd ⊢
    have ih' := ih (by omega)
    have hR : IsCornerInv (seg P 0 (k + d + 1) + seg P (k + d + 1) (n + 1)) a (r 0) := by
      rw [seg_add_seg (Nat.zero_le _) (by omega)]
      exact hc.inv 0 (Nat.zero_le _)
    have id := offdiag_left_gen (x := P k) (y := P (k + d + 1)) (u := P (k + d))
      (v := P (k + d + 1)) (blk_idem hc.orth) (blk_idem hc.orth)
      (blk_mul_blk_of_disjoint hc.orth
        (Finset.Ico_disjoint_Ico_consecutive 0 (k + d + 1) (n + 1)).symm)
      hR (hc.inv (k + d + 1) hkd)
      (blk_mul_P hc.orth (by rw [Finset.mem_Ico]; omega))
      (P_mul_blk hc.orth (by rw [Finset.mem_Ico]; omega))
      (P_mul_blk hc.orth (by rw [Finset.mem_Ico]; omega))
      (hc.orth.idem _) (hc.orth.idem _)
      (blk_mul_mul_blk (by rw [Finset.mem_Ico]; omega) (by rw [Finset.mem_Ico]; omega)
        (fun i hi j hj hne ↦ by
          rw [Finset.mem_Ico] at hi hj
          exact (hc.band j i (by omega) (by omega)).2))
    rw [id, norm_neg]
    have := norm_mul_le_mul (norm_mul_le_mul (hc.norm_PrP hkd hkd (by omega) hkd)
      (hc.norm_a (k + d) (by omega)).2) ih'
    calc _ ≤ 1 / g * h * (c0 * (h / g) ^ d) := this
      _ = c0 * (h / g) ^ (d + 1) := by rw [pow_succ]; ring

/-- Step 6.  `Pinf` is the projection onto the labels outside the window, `R` the resolvent of
the full operator, `r 0` the resolvent of the restriction to the window.  Only ring `n` is joined
to the outside.  Then the difference of the two resolvents on ring `k` is bounded by
`c0² cR h² (h / g) ^ (2 (n - k))`. -/
theorem IsChain.step6_bound (hc : IsChain P a r n h g c0) {Pinf R : A} {cR : ℝ}
    (hinf : Pinf * Pinf = Pinf) (hPinf : ∀ i ≤ n, P i * Pinf = 0 ∧ Pinf * P i = 0)
    (hjoin : ∀ i < n, P i * a * Pinf = 0 ∧ Pinf * a * P i = 0)
    (hR : IsCornerInv (seg P 0 (n + 1) + Pinf) a R)
    (hnPinf : ‖Pinf‖ ≤ 1) (hnR : ‖R‖ ≤ cR)
    (hnainf : ‖P n * a * Pinf‖ ≤ h ∧ ‖Pinf * a * P n‖ ≤ h) {k : ℕ} (hk : k ≤ n) :
    ‖P k * R * P k - P k * r 0 * P k‖ ≤ c0 ^ 2 * cR * h ^ 2 * (h / g) ^ (2 * (n - k)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hmem : ∀ {i : ℕ}, i ∈ Finset.Ico 0 (k + d + 1) ↔ i ≤ k + d := by
    intro i; rw [Finset.mem_Ico]; omega
  have hb1 : seg P 0 (k + d + 1) * a * Pinf = P (k + d) * a * Pinf := by
    have : seg P 0 (k + d + 1) * (a * Pinf) = P (k + d) * (a * Pinf) :=
      blk_mul_eq_single (hmem.mpr le_rfl) (fun i hi hne ↦ by
        rw [← mul_assoc]
        exact (hjoin i (lt_of_le_of_ne (hmem.mp hi) hne)).1)
    simpa only [mul_assoc] using this
  have hb2 : Pinf * a * seg P 0 (k + d + 1) = Pinf * a * P (k + d) :=
    mul_blk_eq_single (hmem.mpr le_rfl) (fun i hi hne ↦
      (hjoin i (lt_of_le_of_ne (hmem.mp hi) hne)).2)
  have id := diag_gen (x := P k) (u := P (k + d)) (v := Pinf) (blk_idem hc.orth) hinf
    (blk_mul_eq_zero fun i hi ↦ (hPinf i (hmem.mp hi)).1)
    (mul_blk_eq_zero fun i hi ↦ (hPinf i (hmem.mp hi)).2)
    hR (hc.inv 0 (Nat.zero_le _))
    (P_mul_blk hc.orth (hmem.mpr hk)) (blk_mul_P hc.orth (hmem.mpr hk))
    (hc.orth.idem _) hinf hinf hinf hb1 hb2
  rw [id]
  have hinfR : ‖Pinf * R * Pinf‖ ≤ cR := by
    have := norm_mul_le_mul (norm_mul_le_mul hnPinf hnR) hnPinf
    rwa [one_mul, mul_one] at this
  have := norm_mul_le_mul (norm_mul_le_mul (norm_mul_le_mul (norm_mul_le_mul
    (hc.chain_up_right k d le_rfl) hnainf.1) hinfR) hnainf.2) (hc.chain_up_left k d le_rfl)
  calc _ ≤ c0 * (h / g) ^ d * h * cR * h * (c0 * (h / g) ^ d) := this
    _ = c0 ^ 2 * cR * h ^ 2 * (h / g) ^ (2 * (k + d - k)) := by
      rw [Nat.add_sub_cancel_left, pow_mul']; ring

/-- Step 7, product formula: for `1 ≤ m ≤ k` the block of `r m` from ring `k` to ring `m` decays
like `(h / g) ^ (k - m)`. -/
theorem IsChain.chain_down_left (hc : IsChain P a r n h g c0) {k : ℕ} (hk : k ≤ n) :
    ∀ d m, 1 ≤ m → m + d = k → ‖P k * r m * P m‖ ≤ 1 / g * (h / g) ^ d := by
  intro d
  induction d with
  | zero =>
    intro m hm1 hmk
    have hmk' : m = k := by omega
    subst hmk'
    simpa using hc.norm_PrP hk hk hm1 hk
  | succ d ih =>
    intro m hm1 hmk
    have ih' := ih (m + 1) (by omega) (by omega)
    have hR : IsCornerInv (P m + seg P (m + 1) (n + 1)) a (r m) := by
      rw [P_add_seg (by omega)]
      exact hc.inv m (by omega)
    have hb : seg P (m + 1) (n + 1) * a * P m = P (m + 1) * a * P m := by
      have : seg P (m + 1) (n + 1) * (a * P m) = P (m + 1) * (a * P m) :=
        blk_mul_eq_single (by rw [Finset.mem_Ico]; omega) (fun i hi hne ↦ by
          rw [Finset.mem_Ico] at hi
          rw [← mul_assoc]
          exact (hc.band m i (by omega) (by omega)).2)
      simpa only [mul_assoc] using this
    have id := offdiag_left_gen (x := P m) (y := P k) (u := P m) (v := P (m + 1))
      (hc.orth.idem m) (blk_idem hc.orth)
      (blk_mul_P_of_notMem hc.orth (by rw [Finset.mem_Ico]; omega))
      hR (hc.inv (m + 1) (by omega))
      (hc.orth.idem m) (P_mul_blk hc.orth (by rw [Finset.mem_Ico]; omega))
      (hc.orth.idem m) (hc.orth.idem _) (hc.orth.idem _) hb
    rw [id, norm_neg]
    have := norm_mul_le_mul (norm_mul_le_mul ih' (hc.norm_a m (by omega)).2)
      (hc.norm_PrP (i := m) (j := m) (by omega) (by omega) hm1 (by omega))
    calc _ ≤ 1 / g * (h / g) ^ d * h * (1 / g) := this
      _ = 1 / g * (h / g) ^ (d + 1) := by rw [pow_succ]; ring

/-- Step 7, product formula, the other side. -/
theorem IsChain.chain_down_right (hc : IsChain P a r n h g c0) {k : ℕ} (hk : k ≤ n) :
    ∀ d m, 1 ≤ m → m + d = k → ‖P m * r m * P k‖ ≤ 1 / g * (h / g) ^ d := by
  intro d
  induction d with
  | zero =>
    intro m hm1 hmk
    have hmk' : m = k := by omega
    subst hmk'
    simpa using hc.norm_PrP hk hk hm1 hk
  | succ d ih =>
    intro m hm1 hmk
    have ih' := ih (m + 1) (by omega) (by omega)
    have hR : IsCornerInv (P m + seg P (m + 1) (n + 1)) a (r m) := by
      rw [P_add_seg (by omega)]
      exact hc.inv m (by omega)
    have hb : P m * a * seg P (m + 1) (n + 1) = P m * a * P (m + 1) :=
      mul_blk_eq_single (by rw [Finset.mem_Ico]; omega) (fun j hj hne ↦ by
        rw [Finset.mem_Ico] at hj
        exact (hc.band m j (by omega) (by omega)).1)
    have id := offdiag_right_gen (x := P m) (y := P k) (u := P m) (v := P (m + 1))
      (hc.orth.idem m) (blk_idem hc.orth)
      (P_mul_blk_of_notMem hc.orth (by rw [Finset.mem_Ico]; omega))
      hR (hc.inv (m + 1) (by omega))
      (hc.orth.idem m) (blk_mul_P hc.orth (by rw [Finset.mem_Ico]; omega))
      (hc.orth.idem m) (hc.orth.idem _) (hc.orth.idem _) hb
    rw [id, norm_neg]
    have := norm_mul_le_mul (norm_mul_le_mul
      (hc.norm_PrP (i := m) (j := m) (by omega) (by omega) hm1 (by omega))
      (hc.norm_a m (by omega)).1) ih'
    calc _ ≤ 1 / g * h * (1 / g * (h / g) ^ d) := this
      _ = 1 / g * (h / g) ^ (d + 1) := by rw [pow_succ]; ring

/-- Step 7.  Removing the core (ring `0`) changes the resolvent on ring `k ≥ 1` by at most
`c0 h² (1 / g)² (h / g) ^ (2 (k - 1))`. -/
theorem IsChain.step7_bound (hc : IsChain P a r n h g c0) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    ‖P k * r 0 * P k - P k * r 1 * P k‖ ≤ c0 * h ^ 2 * (1 / g) ^ 2 * (h / g) ^ (2 * (k - 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1
  have hmem : ∀ {i : ℕ}, i ∈ Finset.Ico 1 (n + 1) ↔ 1 ≤ i ∧ i ≤ n := by
    intro i; rw [Finset.mem_Ico]; omega
  have hR : IsCornerInv (seg P 1 (n + 1) + P 0) a (r 0) := by
    rw [add_comm, P_add_seg (by omega)]
    exact hc.inv 0 (Nat.zero_le _)
  have hb1 : seg P 1 (n + 1) * a * P 0 = P 1 * a * P 0 := by
    have : seg P 1 (n + 1) * (a * P 0) = P 1 * (a * P 0) :=
      blk_mul_eq_single (hmem.mpr ⟨le_rfl, by omega⟩) (fun i hi hne ↦ by
        rw [← mul_assoc]
        exact (hc.band 0 i (by have := hmem.mp hi; omega) (hmem.mp hi).2).2)
    simpa only [mul_assoc] using this
  have hb2 : P 0 * a * seg P 1 (n + 1) = P 0 * a * P 1 :=
    mul_blk_eq_single (hmem.mpr ⟨le_rfl, by omega⟩) (fun j hj hne ↦
      (hc.band 0 j (by have := hmem.mp hj; omega) (hmem.mp hj).2).1)
  have id := diag_gen (x := P (1 + d)) (u := P 1) (v := P 0) (blk_idem hc.orth) (hc.orth.idem 0)
    (blk_mul_P_of_notMem hc.orth (by rw [Finset.mem_Ico]; omega))
    (P_mul_blk_of_notMem hc.orth (by rw [Finset.mem_Ico]; omega))
    hR (hc.inv 1 (by omega))
    (P_mul_blk hc.orth (hmem.mpr ⟨by omega, hk⟩)) (blk_mul_P hc.orth (hmem.mpr ⟨by omega, hk⟩))
    (hc.orth.idem _) (hc.orth.idem _) (hc.orth.idem _) (hc.orth.idem _) hb1 hb2
  rw [id]
  have := norm_mul_le_mul (norm_mul_le_mul (norm_mul_le_mul (norm_mul_le_mul
    (hc.chain_down_left hk d 1 le_rfl rfl) (hc.norm_a 0 (by omega)).2)
    (hc.norm_PrP0 (Nat.zero_le _) (Nat.zero_le _))) (hc.norm_a 0 (by omega)).1)
    (hc.chain_down_right hk d 1 le_rfl rfl)
  calc _ ≤ 1 / g * (h / g) ^ d * h * c0 * h * (1 / g * (h / g) ^ d) := this
    _ = c0 * h ^ 2 * (1 / g) ^ 2 * (h / g) ^ (2 * (1 + d - 1)) := by
      rw [Nat.add_sub_cancel_left, pow_mul']; ring

end Chain

end WTruncation
