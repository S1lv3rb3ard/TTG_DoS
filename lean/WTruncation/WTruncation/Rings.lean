import WTruncation.Cone

/-!
# Steps 2 and 3: the ring decomposition is tridiagonal

The rings are those of (S2.136)–(S2.138) and (S2.144), with `W^{(m)} = W₀ + m (W - W₀)/N`:

* `U_0 = {r < W₀}`,
* `U_m = {W^{(m-1)} ≤ r < W^{(m)}}` for `1 ≤ m ≤ N`,
* `U_∞ = {W ≤ r}`.

Here `r` is the length `‖ζ_x‖` of the shifted momentum (rings of the window, Step 2) or the
Dirac distance (rings of the selection about both `K`-points, Step 3).

Main results:
* `ring_adjacent`, `ring_outer`: if `r` and `r'` differ by at most the ring width, their rings
  are equal or neighbours, and `U_∞` is reached only from the last ring.
* `window_ring_adjacent`, `window_ring_outer`: Step 2, for a nonzero interlayer entry.
* `selection_ring_adjacent`, `selection_ring_outer`: Step 3.
* `exists_inRing`, `inRing_unique`: the rings `U_0, …, U_N` partition `{r < W}`.
-/

namespace WTruncation

open Complex Metric

/-- `W^{(m)} = W₀ + m (W - W₀)/N`, the radii of (S2.144). -/
noncomputable def ringRadius (W₀ W : ℝ) (N m : ℕ) : ℝ := W₀ + m * ((W - W₀) / N)

/-- `r` lies in the ring `U_m`, `0 ≤ m ≤ N`: `r < W^{(m)}`, and `W^{(m-1)} ≤ r` if `m ≥ 1`. -/
def InRing (W₀ W : ℝ) (N m : ℕ) (r : ℝ) : Prop :=
  m ≤ N ∧ r < ringRadius W₀ W N m ∧ ∀ j : ℕ, m = j + 1 → ringRadius W₀ W N j ≤ r

section rings

variable {W₀ W : ℝ} {N m m' : ℕ} {r r' : ℝ}

theorem ringRadius_zero : ringRadius W₀ W N 0 = W₀ := by
  simp [ringRadius]

theorem ringRadius_top (hN : N ≠ 0) : ringRadius W₀ W N N = W := by
  have h : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  unfold ringRadius
  field_simp
  ring

theorem ringRadius_succ (m : ℕ) :
    ringRadius W₀ W N (m + 1) = ringRadius W₀ W N m + (W - W₀) / N := by
  unfold ringRadius
  push_cast
  ring

theorem ringRadius_mono (hw : 0 ≤ (W - W₀) / N) (h : m ≤ m') :
    ringRadius W₀ W N m ≤ ringRadius W₀ W N m' := by
  unfold ringRadius
  have : (m : ℝ) ≤ m' := Nat.cast_le.mpr h
  have := mul_le_mul_of_nonneg_right this hw
  linarith

/-- The core `U_0` is `{r < W₀}`. -/
theorem inRing_zero_iff : InRing W₀ W N 0 r ↔ r < W₀ := by
  unfold InRing
  rw [ringRadius_zero]
  constructor
  · exact fun h ↦ h.2.1
  · exact fun h ↦ ⟨Nat.zero_le N, h, fun j hj ↦ absurd hj (by omega)⟩

/-- Outside the core, `W₀ ≤ r`: the labels of the rings `U_1, …, U_N` are at least `W₀` away. -/
theorem le_of_inRing (hw : 0 ≤ (W - W₀) / N) (h : InRing W₀ W N m r) (hm : m ≠ 0) : W₀ ≤ r := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm
  have h1 := h.2.2 j rfl
  have h2 := ringRadius_mono (W₀ := W₀) (W := W) (N := N) hw (Nat.zero_le j)
  rw [ringRadius_zero] at h2
  linarith

/-- Inside the rings, `r < W`. -/
theorem lt_of_inRing (hN : N ≠ 0) (hw : 0 ≤ (W - W₀) / N) (h : InRing W₀ W N m r) : r < W := by
  have h1 := ringRadius_mono (W₀ := W₀) (W := W) (N := N) hw h.1
  rw [ringRadius_top hN] at h1
  linarith [h.2.1]

/-- If `r' ≤ r + (W - W₀)/N`, the ring of `r'` is at most one step outside the ring of `r`. -/
theorem ring_le_succ (hw : 0 ≤ (W - W₀) / N) (h : InRing W₀ W N m r) (h' : InRing W₀ W N m' r')
    (hrr : r' ≤ r + (W - W₀) / N) : m' ≤ m + 1 := by
  by_contra hcon
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show m' ≠ 0 by omega)
  have h1 := h'.2.2 j rfl
  have h2 := h.2.1
  have h3 := ringRadius_mono (W₀ := W₀) (W := W) (N := N) hw (show m + 1 ≤ j by omega)
  rw [ringRadius_succ] at h3
  linarith

/-- **Tridiagonal structure.** If `|r' - r|` is at most the ring width `(W - W₀)/N`, the rings
of `r` and `r'` are equal or neighbours. -/
theorem ring_adjacent (h : InRing W₀ W N m r) (h' : InRing W₀ W N m' r')
    (hrr : |r' - r| ≤ (W - W₀) / N) : m' ≤ m + 1 ∧ m ≤ m' + 1 := by
  have hw : 0 ≤ (W - W₀) / N := le_trans (abs_nonneg _) hrr
  rw [abs_sub_le_iff] at hrr
  exact ⟨ring_le_succ hw h h' (by linarith), ring_le_succ hw h' h (by linarith)⟩

/-- **The outer set is joined only to the last ring.** If `r` lies in `U_m`, `W ≤ r'` and
`r' ≤ r + (W - W₀)/N`, then `m = N`. -/
theorem ring_outer (hN : N ≠ 0) (hw : 0 ≤ (W - W₀) / N) (h : InRing W₀ W N m r) (h' : W ≤ r')
    (hrr : r' ≤ r + (W - W₀) / N) : m = N := by
  by_contra hcon
  have hlt : m + 1 ≤ N := by
    have := h.1
    omega
  have h1 := ringRadius_mono (W₀ := W₀) (W := W) (N := N) hw hlt
  rw [ringRadius_succ, ringRadius_top hN] at h1
  linarith [h.2.1]

/-- The rings `U_0, …, U_N` cover `{r < W}`. -/
theorem exists_inRing (hN : N ≠ 0) (hr : r < W) : ∃ m, InRing W₀ W N m r := by
  classical
  have hex : ∃ m, m ≤ N ∧ r < ringRadius W₀ W N m :=
    ⟨N, le_rfl, by rw [ringRadius_top hN]; exact hr⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro j hj
  by_contra hlt
  push Not at hlt
  have hjN : j ≤ N := by
    have := (Nat.find_spec hex).1
    omega
  exact Nat.find_min hex (m := j) (by omega) ⟨hjN, hlt⟩

/-- The rings are disjoint. -/
theorem inRing_unique (hw : 0 ≤ (W - W₀) / N) (h : InRing W₀ W N m r) (h' : InRing W₀ W N m' r) :
    m = m' := by
  have h1 := ring_le_succ hw h h' (by linarith)
  have h2 := ring_le_succ hw h' h (by linarith)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show m' ≠ 0 by omega)
    have h3 := h'.2.2 j rfl
    have h4 := ringRadius_mono (W₀ := W₀) (W := W) (N := N) hw (show m ≤ j by omega)
    linarith [h.2.1]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show m ≠ 0 by omega)
    have h3 := h.2.2 j rfl
    have h4 := ringRadius_mono (W₀ := W₀) (W := W) (N := N) hw (show m' ≤ j by omega)
    linarith [h'.2.1]

end rings

section window

variable {ι : Type*} (θ : ι → ℝ) (q Kt : ℂ) (i k l : ι) (Gi Gk Gl : ℂ) (τ W₀ W : ℝ) (N m m' : ℕ)

/-- **Step 2, rings of the window.** Let a nonzero interlayer entry join the labels
`x = ((G_k, G_l), i)` and `y = ((G_i', G_l), k)`, so that `‖ξ‖ ≤ τ` for `ξ = q + G_i' + G_k + G_l`.
If the ring width `(W - W₀)/N` is at least `2 |sin((θ_i - θ_k)/2)| (τ + W)` and `x`, `y` lie in
the window rings `U_m`, `U_{m'}`, then `|m - m'| ≤ 1`. -/
theorem window_ring_adjacent (hN : N ≠ 0) (hW₀ : W₀ ≤ W) (hξ : ‖q + Gi + Gk + Gl‖ ≤ τ)
    (hwidth : 2 * |Real.sin ((θ i - θ k) / 2)| * (τ + W) ≤ (W - W₀) / N)
    (hx : InRing W₀ W N m ‖shifted θ q Kt i k l Gk Gl‖)
    (hy : InRing W₀ W N m' ‖shifted θ q Kt k i l Gi Gl‖) :
    m' ≤ m + 1 ∧ m ≤ m' + 1 := by
  have hw : 0 ≤ (W - W₀) / N := div_nonneg (by linarith) (Nat.cast_nonneg N)
  have hxW := lt_of_inRing hN hw hx
  have h := abs_norm_shifted_sub_le θ q Kt i k l Gi Gk Gl τ W hξ hxW.le
  exact ring_adjacent hx hy (le_trans h hwidth)

/-- **Step 2, the outer set.** With the same entry and ring width: if `x` lies in the window
ring `U_m` and `y` lies outside the window, `W ≤ ‖ζ_y‖`, then `m = N`. The labels outside the
window are joined only to the last ring. -/
theorem window_ring_outer (hN : N ≠ 0) (hW₀ : W₀ ≤ W) (hξ : ‖q + Gi + Gk + Gl‖ ≤ τ)
    (hwidth : 2 * |Real.sin ((θ i - θ k) / 2)| * (τ + W) ≤ (W - W₀) / N)
    (hx : InRing W₀ W N m ‖shifted θ q Kt i k l Gk Gl‖)
    (hy : W ≤ ‖shifted θ q Kt k i l Gi Gl‖) :
    m = N := by
  have hw : 0 ≤ (W - W₀) / N := div_nonneg (by linarith) (Nat.cast_nonneg N)
  have hxW := lt_of_inRing hN hw hx
  have h := abs_norm_shifted_sub_le θ q Kt i k l Gi Gk Gl τ W hξ hxW.le
  rw [abs_sub_le_iff] at h
  exact ring_outer hN hw hx hy (by linarith)

end window

section selection

variable {ι : Type*} (Λ : AddSubgroup ℂ) (K0 : Set ℂ) (hK : ∀ p ∈ K0, ∀ g ∈ Λ, p + g ∈ K0)
  (θ : ι → ℝ) (i k : ι) (ξ Gi Gk : ℂ) (hGi : Gi ∈ layerSet θ (Λ : Set ℂ) i)
  (hGk : Gk ∈ layerSet θ (Λ : Set ℂ) k) (τ W₀ W : ℝ) (N m m' : ℕ)

include hK hGi hGk

/-- One nonzero interlayer entry changes the Dirac distance by at most the ring width. -/
theorem abs_diracDist_sub_le_width (hW : 0 ≤ W) (hξ : ‖ξ‖ ≤ τ)
    (hwidth : 2 * |Real.sin ((θ i - θ k) / 2)| * (τ + W) ≤ (W - W₀) / N) :
    |infDist (ξ - Gi) (layerSet θ K0 i) - infDist (ξ - Gk) (layerSet θ K0 k)|
      ≤ (W - W₀) / N := by
  have h := abs_diracDist_sub_le Λ K0 hK θ i k ξ Gi Gk hGi hGk
  have hs : 0 ≤ 2 * |Real.sin ((θ i - θ k) / 2)| := by positivity
  have h2 : 2 * |Real.sin ((θ i - θ k) / 2)| * ‖ξ‖ ≤ 2 * |Real.sin ((θ i - θ k) / 2)| * (τ + W) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  linarith

/-- **Step 3, rings of the selection about both `K`-points.** Let a nonzero interlayer entry
join a label of layer `i` with momentum `ξ - G_i'` and a label of layer `k` with momentum
`ξ - G_k`, `‖ξ‖ ≤ τ`. If the two labels lie in the rings `U^λ_m`, `U^λ_{m'}` by the Dirac
distance, then `|m - m'| ≤ 1`. -/
theorem selection_ring_adjacent (hW : 0 ≤ W) (hξ : ‖ξ‖ ≤ τ)
    (hwidth : 2 * |Real.sin ((θ i - θ k) / 2)| * (τ + W) ≤ (W - W₀) / N)
    (hx : InRing W₀ W N m (infDist (ξ - Gi) (layerSet θ K0 i)))
    (hy : InRing W₀ W N m' (infDist (ξ - Gk) (layerSet θ K0 k))) :
    m' ≤ m + 1 ∧ m ≤ m' + 1 := by
  have h := abs_diracDist_sub_le_width Λ K0 hK θ i k ξ Gi Gk hGi hGk τ W₀ W N hW hξ hwidth
  rw [abs_sub_comm] at h
  exact ring_adjacent hx hy h

/-- **Step 3, the outer set.** If the label of layer `i` lies in the ring `U^λ_m` and the label
of layer `k` lies in `U^λ_∞` (Dirac distance at least `W`), then `m = N`. -/
theorem selection_ring_outer (hN : N ≠ 0) (hW₀ : W₀ ≤ W) (hW : 0 ≤ W) (hξ : ‖ξ‖ ≤ τ)
    (hwidth : 2 * |Real.sin ((θ i - θ k) / 2)| * (τ + W) ≤ (W - W₀) / N)
    (hx : InRing W₀ W N m (infDist (ξ - Gi) (layerSet θ K0 i)))
    (hy : W ≤ infDist (ξ - Gk) (layerSet θ K0 k)) :
    m = N := by
  have hw : 0 ≤ (W - W₀) / N := div_nonneg (by linarith) (Nat.cast_nonneg N)
  have h := abs_diracDist_sub_le_width Λ K0 hK θ i k ξ Gi Gk hGi hGk τ W₀ W N hW hξ hwidth
  rw [abs_sub_le_iff] at h
  exact ring_outer hN hw hx hy (by linarith)

end selection

end WTruncation
