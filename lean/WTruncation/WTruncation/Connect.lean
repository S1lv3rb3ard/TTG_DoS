import WTruncation.Disk
import WTruncation.Reduce

/-!
# Connectedness of the `W`-truncation (Theorem S1.4), lattice form

Layer `t` has the reciprocal lattice `B_t (ℤ + ℤ ω)`, where `B_t ≠ 0` is a complex number (the
first column of the matrix `B_t`; for the manuscript `B_t = e^{iθ_t} b`). An index of layer `j`
is a pair `x = (m, m')` of integer pairs, with `G_k = B_k m` and `G_l = B_l m'`; the orbital index
is omitted, since neither the window, nor the selection, nor the pseudometric depends on it.

* `zmom` is `z(m, m') = c + (B_k - B_j) m + (B_l - B_j) m'` with `c = q - K̃`;
* `window` is `𝒲_j^*(q, W_j)` in the form (S2.64): `‖z(m, m')‖ < W_j`;
* `selection` is `λ_j(q, W_j)`: `‖[q + G_k + G_l]_j - K̃‖ < W_j`;
* `dist2` is the pseudometric `𝔡_jj`;
* `layerconnect_lattice` is Theorem S1.4 in this form.
-/

namespace WTruncation

open Relation

/-- An index of layer `j` without its orbital part: `(m, m')` with `G_k = B_k m`, `G_l = B_l m'`. -/
abbrev Idx := (ℤ × ℤ) × (ℤ × ℤ)

/-- `z(m, m') = c + (B_k - B_j) m + (B_l - B_j) m'`. -/
noncomputable def zmom (Bj Bk Bl c : ℂ) (x : Idx) : ℂ :=
  c + (Bk - Bj) * eis x.1 + (Bl - Bj) * eis x.2

/-- The window `𝒲_j^*(q, W_j)`, as in (S2.64), with `c = q - K̃`. -/
def window (Bj Bk Bl c : ℂ) (W : ℝ) : Set Idx := {x | ‖zmom Bj Bk Bl c x‖ < W}

/-- The momentum window selection `λ_j(q, W_j)`. -/
def selection (Bj Bk Bl q Kt : ℂ) (W : ℝ) : Set Idx :=
  {x | ‖red Bj (q + Bk * eis x.1 + Bl * eis x.2) - Kt‖ < W}

/-- The pseudometric `𝔡_jj(x, x') = ‖(G_k ⊕ G_l) - (G_k' ⊕ G_l')‖₂`. -/
noncomputable def dist2 (Bk Bl : ℂ) (x x' : Idx) : ℝ :=
  Real.sqrt (‖Bk * eis x.1 - Bk * eis x'.1‖ ^ 2 + ‖Bl * eis x.2 - Bl * eis x'.2‖ ^ 2)

/-- Every nonzero vector of `ℤ + ℤ ω` has length at least `1`. -/
theorem one_le_norm_eis {n : ℤ × ℤ} (hn : n ≠ 0) : 1 ≤ ‖eis n‖ := by
  have h0 := qf_nonneg n
  have h1 : qf n ≠ 0 := fun h ↦ hn ((qf_eq_zero_iff n).mp h)
  have h2 : (1 : ℤ) ≤ qf n := by omega
  have h3 : (1 : ℝ) ≤ ‖eis n‖ ^ 2 := by rw [sq_norm_eis]; exact_mod_cast h2
  nlinarith [norm_nonneg (eis n)]

theorem zmom_swap (Bj Bk Bl c : ℂ) (x : Idx) : zmom Bj Bl Bk c x.swap = zmom Bj Bk Bl c x := by
  simp only [zmom, Prod.fst_swap, Prod.snd_swap]
  ring

theorem dist2_swap (Bk Bl : ℂ) (x x' : Idx) : dist2 Bk Bl x.swap x'.swap = dist2 Bl Bk x x' := by
  simp only [dist2, Prod.fst_swap, Prod.snd_swap]
  rw [add_comm]

/-- The `0` index belongs to the window. -/
theorem zero_mem_window (Bj Bk Bl c : ℂ) (W : ℝ) (hc : ‖c‖ < W) : (0 : Idx) ∈ window Bj Bk Bl c W := by
  show ‖zmom Bj Bk Bl c 0‖ < W
  simpa [zmom, eis_zero] using hc

/-- Equation (S2.65): an index belongs to `λ_j(q, W_j)` if and only if
`z(m, m') ∈ B_{W_j}(0) + ℛ_j^*`. -/
theorem mem_selection_iff (Bj Bk Bl q Kt : ℂ) (W : ℝ) (hBj : Bj ≠ 0)
    (hW : W ≤ ‖Bj‖ / Real.sqrt 3 / 2) (hK : Kt = Kpt Bj ∨ Kt = Kpt' Bj) (x : Idx) :
    x ∈ selection Bj Bk Bl q Kt W ↔ ∃ n : ℤ × ℤ, ‖zmom Bj Bk Bl (q - Kt) x - Bj * eis n‖ < W := by
  have e : q + Bk * eis x.1 + Bl * eis x.2
      = Kt + (zmom Bj Bk Bl (q - Kt) x + Bj * eis (x.1 + x.2)) := by
    unfold zmom
    rw [eis_add]
    ring
  show ‖red Bj (q + Bk * eis x.1 + Bl * eis x.2) - Kt‖ < W ↔ _
  rw [e, reduce_iff Bj Kt _ W hBj hW hK]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n - (x.1 + x.2), ?_⟩
    have e2 : zmom Bj Bk Bl (q - Kt) x - Bj * eis (n - (x.1 + x.2))
        = zmom Bj Bk Bl (q - Kt) x + Bj * eis (x.1 + x.2) - Bj * eis n := by
      rw [eis_sub]
      ring
    rwa [e2]
  · rintro ⟨n, hn⟩
    refine ⟨n + (x.1 + x.2), ?_⟩
    have e2 : zmom Bj Bk Bl (q - Kt) x + Bj * eis (x.1 + x.2) - Bj * eis (n + (x.1 + x.2))
        = zmom Bj Bk Bl (q - Kt) x - Bj * eis n := by
      rw [eis_add n (x.1 + x.2)]
      ring
    rwa [e2]

/-- `𝒲_j^*(q, W_j) ⊂ λ_j(q, W_j)`. -/
theorem window_subset_selection (Bj Bk Bl q Kt : ℂ) (W : ℝ) (hBj : Bj ≠ 0)
    (hW : W ≤ ‖Bj‖ / Real.sqrt 3 / 2) (hK : Kt = Kpt Bj ∨ Kt = Kpt' Bj) :
    window Bj Bk Bl (q - Kt) W ⊆ selection Bj Bk Bl q Kt W := by
  intro x hx
  rw [mem_selection_iff Bj Bk Bl q Kt W hBj hW hK]
  refine ⟨0, ?_⟩
  have hx' : ‖zmom Bj Bk Bl (q - Kt) x‖ < W := hx
  simpa [eis_zero] using hx'

/-- One step in `S` in one of the two layers, between two indices of the window. -/
def winStep (Bj Bk Bl c : ℂ) (W : ℝ) (x x' : Idx) : Prop :=
  x ∈ window Bj Bk Bl c W ∧ x' ∈ window Bj Bk Bl c W ∧
    ((x'.2 = x.2 ∧ x'.1 - x.1 ∈ S) ∨ (x'.1 = x.1 ∧ x'.2 - x.2 ∈ S))

/-- The fibre `X_{m'}` of the window is a disc of the lattice `(B_k - B_j)(ℤ + ℤ ω)`. -/
theorem mem_window_iff_disc (Bj Bk Bl c : ℂ) (W : ℝ) (m m' : ℤ × ℤ) :
    (m, m') ∈ window Bj Bk Bl c W ↔ m ∈ disc (Bk - Bj) (-c - (Bl - Bj) * eis m') W := by
  have e : (Bk - Bj) * eis m - (-c - (Bl - Bj) * eis m') = zmom Bj Bk Bl c (m, m') := by
    simp only [zmom]
    ring
  show ‖zmom Bj Bk Bl c (m, m')‖ < W ↔ ‖(Bk - Bj) * eis m - (-c - (Bl - Bj) * eis m')‖ < W
  rw [e]

/-- A sequence of steps inside a fibre is a sequence of steps inside the window. -/
theorem winStep_of_disc (Bj Bk Bl c : ℂ) (W : ℝ) (m' : ℤ × ℤ) {u v : ℤ × ℤ}
    (h : ReflTransGen (discStep (Bk - Bj) (-c - (Bl - Bj) * eis m') W) u v) :
    ReflTransGen (winStep Bj Bk Bl c W) (u, m') (v, m') := by
  refine ReflTransGen.lift (fun u ↦ ((u, m') : Idx)) ?_ u v h
  rintro a b ⟨ha, hb, hs⟩
  exact ⟨(mem_window_iff_disc Bj Bk Bl c W a m').mpr ha,
    (mem_window_iff_disc Bj Bk Bl c W b m').mpr hb, Or.inl ⟨rfl, hs⟩⟩

/-- **Connectedness of the window** (first half of the proof of Theorem S1.4), for the case in
which the disc lemma is applied in layer `k`: if `β_{jk} + (√3/2) β_{jl} < W_j`, any two indices
of the window are joined inside the window by steps in `S` in one of the two layers. Here
`β_{jk} = ‖B_k - B_j‖ / √3` and `(√3/2) β_{jl} = ‖B_l - B_j‖ / 2`. -/
theorem window_connected_aux (Bj Bk Bl c : ℂ) (W : ℝ) (hk : Bk ≠ Bj)
    (hW : ‖Bk - Bj‖ / Real.sqrt 3 + ‖Bl - Bj‖ / 2 < W) {x x' : Idx}
    (hx : x ∈ window Bj Bk Bl c W) (hx' : x' ∈ window Bj Bk Bl c W) :
    ReflTransGen (winStep Bj Bk Bl c W) x x' := by
  have ha : Bk - Bj ≠ 0 := sub_ne_zero.mpr hk
  let T : Set (ℤ × ℤ) :=
    {n' | ∃ b, (b, n') ∈ window Bj Bk Bl c W ∧ ReflTransGen (winStep Bj Bk Bl c W) x (b, n')}
  have h0 : x.2 ∈ T := ⟨x.1, hx, ReflTransGen.refl⟩
  have hT : ∀ n' ∈ T, ∀ s ∈ S, n' + s ∈ T := by
    rintro n' ⟨b, hb, hxb⟩ s hs
    obtain ⟨a₁, h1, h2⟩ := exists_mem_disc_inter (Bk - Bj) (Bl - Bj) (-c - (Bl - Bj) * eis n') W
      ha hs hW
    have e : -c - (Bl - Bj) * eis n' - (Bl - Bj) * eis s = -c - (Bl - Bj) * eis (n' + s) := by
      rw [eis_add]
      ring
    rw [e] at h2
    have hw1 : (a₁, n') ∈ window Bj Bk Bl c W := (mem_window_iff_disc Bj Bk Bl c W a₁ n').mpr h1
    have hw2 : (a₁, n' + s) ∈ window Bj Bk Bl c W :=
      (mem_window_iff_disc Bj Bk Bl c W a₁ (n' + s)).mpr h2
    have hfib := winStep_of_disc Bj Bk Bl c W n'
      (disc_connected (Bk - Bj) _ W ha ((mem_window_iff_disc Bj Bk Bl c W b n').mp hb) h1)
    have hstep : winStep Bj Bk Bl c W (a₁, n') (a₁, n' + s) :=
      ⟨hw1, hw2, Or.inr ⟨rfl, by simpa using hs⟩⟩
    exact ⟨a₁, hw2, (hxb.trans hfib).tail hstep⟩
  obtain ⟨b, hb, hxb⟩ := mem_of_closed_S T x.2 h0 hT x'.2
  have hfib := winStep_of_disc Bj Bk Bl c W x'.2
    (disc_connected (Bk - Bj) _ W ha ((mem_window_iff_disc Bj Bk Bl c W b x'.2).mp hb)
      ((mem_window_iff_disc Bj Bk Bl c W x'.1 x'.2).mp hx'))
  exact hxb.trans hfib

/-- A step in `S` in one of the two layers has `𝔡_jj`-length at most `μ_j`, if `μ_j` is at least
the length of the admissible lattice steps (condition (S1.9)). -/
theorem dist2_le_of_winStep (Bj Bk Bl c : ℂ) (W μ : ℝ)
    (hμ : ∀ s ∈ S, ‖Bk * eis s‖ ≤ μ ∧ ‖Bl * eis s‖ ≤ μ) {x x' : Idx}
    (h : winStep Bj Bk Bl c W x x') : dist2 Bk Bl x' x ≤ μ := by
  obtain ⟨-, -, ⟨h2, hs⟩ | ⟨h1, hs⟩⟩ := h
  · unfold dist2
    rw [h2, sub_self, norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _),
      ← mul_sub, ← eis_sub]
    exact (hμ _ hs).1
  · unfold dist2
    rw [h1, sub_self, norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _),
      ← mul_sub, ← eis_sub]
    exact (hμ _ hs).2

/-- **Connectedness of the window**: under condition (S1.10),
`β_{j,min} + (√3/2) β_{j,max} < W_j`, any two indices of the window are joined by a
`(μ_j, 𝔡_jj)`-path in the window. -/
theorem window_connected (Bj Bk Bl c : ℂ) (W μ : ℝ) (hk : Bk ≠ Bj) (hl : Bl ≠ Bj)
    (hμ : ∀ s ∈ S, ‖Bk * eis s‖ ≤ μ ∧ ‖Bl * eis s‖ ≤ μ)
    (h2 : min (‖Bk - Bj‖ / Real.sqrt 3) (‖Bl - Bj‖ / Real.sqrt 3)
      + Real.sqrt 3 / 2 * max (‖Bk - Bj‖ / Real.sqrt 3) (‖Bl - Bj‖ / Real.sqrt 3) < W)
    {x x' : Idx} (hx : x ∈ window Bj Bk Bl c W) (hx' : x' ∈ window Bj Bk Bl c W) :
    ReflTransGen (fun a b ↦ b ∈ window Bj Bk Bl c W ∧ dist2 Bk Bl b a ≤ μ) x x' := by
  have h3 := sqrt3_pos
  have hhalf : ∀ r : ℝ, Real.sqrt 3 / 2 * (r / Real.sqrt 3) = r / 2 := by
    intro r
    field_simp
  rcases le_total (‖Bk - Bj‖ / Real.sqrt 3) (‖Bl - Bj‖ / Real.sqrt 3) with hle | hle
  · rw [min_eq_left hle, max_eq_right hle, hhalf] at h2
    refine ReflTransGen.mono ?_ x x' (window_connected_aux Bj Bk Bl c W hk h2 hx hx')
    intro a b hab
    exact ⟨hab.2.1, dist2_le_of_winStep Bj Bk Bl c W μ hμ hab⟩
  · rw [min_eq_right hle, max_eq_left hle, hhalf] at h2
    have hsw : ∀ y : Idx, y ∈ window Bj Bk Bl c W → y.swap ∈ window Bj Bl Bk c W := by
      intro y hy
      show ‖zmom Bj Bl Bk c y.swap‖ < W
      rw [zmom_swap]
      exact hy
    have hpath := window_connected_aux Bj Bl Bk c W hl h2 (hsw x hx) (hsw x' hx')
    have hlift := ReflTransGen.lift (p := fun a b ↦ b ∈ window Bj Bk Bl c W ∧ dist2 Bk Bl b a ≤ μ)
      Prod.swap ?_ x.swap x'.swap hpath
    · simpa [Function.onFun] using hlift
    · intro a b hab
      refine ⟨?_, ?_⟩
      · show ‖zmom Bj Bk Bl c b.swap‖ < W
        rw [zmom_swap]
        exact hab.2.1
      · rw [dist2_swap]
        exact dist2_le_of_winStep Bj Bl Bk c W μ (fun s hs ↦ ⟨(hμ s hs).2, (hμ s hs).1⟩) hab

/-- **Second half of the proof of Theorem S1.4**: under condition (S1.11),
`2 W_j + M_j(μ_j) ≤ √3 ‖K_j - K_j'‖ = ‖B_j‖`, a `(μ_j, 𝔡_jj)`-path in `λ_j(q, W_j)` that starts
at the `0` index stays in the window. Here `M` is any bound for the change of the shifted momentum
over steps of `𝔡_jj`-length at most `μ_j`. -/
theorem reach_selection_subset_window (Bj Bk Bl q Kt : ℂ) (W μ M : ℝ) (hBj : Bj ≠ 0)
    (hW : W ≤ ‖Bj‖ / Real.sqrt 3 / 2) (hK : Kt = Kpt Bj ∨ Kt = Kpt' Bj) (hq : ‖q - Kt‖ < W)
    (hM : ∀ n n' : ℤ × ℤ, Real.sqrt (‖Bk * eis n‖ ^ 2 + ‖Bl * eis n'‖ ^ 2) ≤ μ →
      ‖(Bk - Bj) * eis n + (Bl - Bj) * eis n'‖ ≤ M)
    (h3 : 2 * W + M ≤ ‖Bj‖) :
    Reach (selection Bj Bk Bl q Kt W) (dist2 Bk Bl) μ 0 ⊆ window Bj Bk Bl (q - Kt) W := by
  intro y hy
  obtain ⟨-, hpath⟩ := (mem_reach_iff _ _ _ _ _).mp hy
  clear hy
  induction hpath with
  | refl => exact zero_mem_window Bj Bk Bl (q - Kt) W hq
  | @tail b c _ hbc ih =>
    obtain ⟨hsel, hd⟩ := hbc
    have hb : ‖zmom Bj Bk Bl (q - Kt) b‖ < W := ih
    have hstep : ‖zmom Bj Bk Bl (q - Kt) c - zmom Bj Bk Bl (q - Kt) b‖ ≤ M := by
      have e : zmom Bj Bk Bl (q - Kt) c - zmom Bj Bk Bl (q - Kt) b
          = (Bk - Bj) * eis (c.1 - b.1) + (Bl - Bj) * eis (c.2 - b.2) := by
        simp only [zmom, eis_sub]
        ring
      rw [e]
      apply hM
      have e2 : Real.sqrt (‖Bk * eis (c.1 - b.1)‖ ^ 2 + ‖Bl * eis (c.2 - b.2)‖ ^ 2)
          = dist2 Bk Bl c b := by
        simp only [dist2, eis_sub, mul_sub]
      rw [e2]
      exact hd
    obtain ⟨n, hn⟩ := (mem_selection_iff Bj Bk Bl q Kt W hBj hW hK c).mp hsel
    by_cases hn0 : n = 0
    · subst hn0
      show ‖zmom Bj Bk Bl (q - Kt) c‖ < W
      simpa [eis_zero] using hn
    · exfalso
      have h1 : ‖Bj‖ ≤ ‖Bj * eis n‖ := by
        rw [Complex.norm_mul]
        exact le_mul_of_one_le_right (norm_nonneg _) (one_le_norm_eis hn0)
      have e : Bj * eis n = zmom Bj Bk Bl (q - Kt) b
          + (zmom Bj Bk Bl (q - Kt) c - zmom Bj Bk Bl (q - Kt) b)
          - (zmom Bj Bk Bl (q - Kt) c - Bj * eis n) := by ring
      have h2 : ‖Bj * eis n‖ ≤ ‖zmom Bj Bk Bl (q - Kt) b‖
          + ‖zmom Bj Bk Bl (q - Kt) c - zmom Bj Bk Bl (q - Kt) b‖
          + ‖zmom Bj Bk Bl (q - Kt) c - Bj * eis n‖ := by
        have t1 := norm_sub_le (zmom Bj Bk Bl (q - Kt) b
          + (zmom Bj Bk Bl (q - Kt) c - zmom Bj Bk Bl (q - Kt) b))
          (zmom Bj Bk Bl (q - Kt) c - Bj * eis n)
        have t2 := norm_add_le (zmom Bj Bk Bl (q - Kt) b)
          (zmom Bj Bk Bl (q - Kt) c - zmom Bj Bk Bl (q - Kt) b)
        rw [← e] at t1
        linarith
      linarith

/-- **Theorem S1.4, lattice form.** Let `K̃ ∈ {K_j, K_j'}` with `‖q - K̃‖ < W_j`. If
`W_j < ‖K‖ / 2` (with `‖K‖ = ‖B_j‖ / √3`), `μ_j` is at least the length of the admissible lattice
steps, `β_{j,min} + (√3/2) β_{j,max} < W_j` and `2 W_j + M ≤ √3 ‖K‖ = ‖B_j‖`, where `M` bounds
the change of the shifted momentum over steps of `𝔡_jj`-length at most `μ_j`, then the window is
`(μ_j, 𝔡_jj)`-connected relative to `0`, and it equals `Λ^*_{μ_j d_j}(q, W_j)`. -/
theorem layerconnect_lattice (Bj Bk Bl q Kt : ℂ) (W μ M : ℝ) (hBj : Bj ≠ 0) (hk : Bk ≠ Bj)
    (hl : Bl ≠ Bj) (hK : Kt = Kpt Bj ∨ Kt = Kpt' Bj) (hq : ‖q - Kt‖ < W)
    (hW : W < ‖Bj‖ / Real.sqrt 3 / 2)
    (hμ : ∀ s ∈ S, ‖Bk * eis s‖ ≤ μ ∧ ‖Bl * eis s‖ ≤ μ)
    (h2 : min (‖Bk - Bj‖ / Real.sqrt 3) (‖Bl - Bj‖ / Real.sqrt 3)
      + Real.sqrt 3 / 2 * max (‖Bk - Bj‖ / Real.sqrt 3) (‖Bl - Bj‖ / Real.sqrt 3) < W)
    (hM : ∀ n n' : ℤ × ℤ, Real.sqrt (‖Bk * eis n‖ ^ 2 + ‖Bl * eis n'‖ ^ 2) ≤ μ →
      ‖(Bk - Bj) * eis n + (Bl - Bj) * eis n'‖ ≤ M)
    (h3 : 2 * W + M ≤ ‖Bj‖) :
    Reach (window Bj Bk Bl (q - Kt) W) (dist2 Bk Bl) μ 0 = window Bj Bk Bl (q - Kt) W ∧
      window Bj Bk Bl (q - Kt) W = Reach (selection Bj Bk Bl q Kt W) (dist2 Bk Bl) μ 0 := by
  have h0 := zero_mem_window Bj Bk Bl (q - Kt) W hq
  have hconn : Reach (window Bj Bk Bl (q - Kt) W) (dist2 Bk Bl) μ 0
      = window Bj Bk Bl (q - Kt) W := by
    apply Set.Subset.antisymm (reach_subset _ _ _ _)
    intro x hx
    exact (mem_reach_iff _ _ _ _ _).mpr
      ⟨h0, window_connected Bj Bk Bl (q - Kt) W μ hk hl hμ h2 h0 hx⟩
  refine ⟨hconn, Set.Subset.antisymm ?_ ?_⟩
  · rw [← hconn]
    exact reach_mono (window_subset_selection Bj Bk Bl q Kt W hBj hW.le hK) _ _ _
  · exact reach_selection_subset_window Bj Bk Bl q Kt W μ M hBj hW.le hK hq hM h3

end WTruncation
