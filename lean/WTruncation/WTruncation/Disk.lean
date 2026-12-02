import WTruncation.Paths

/-!
# Lattice points of a scaled hexagonal lattice in a disc (Lemmas S2.2 and S2.3)

For a complex number `a ≠ 0`, the lattice `a (ℤ + ℤ ω)` models the moiré reciprocal lattice
`(B_t - B_j) ℤ²` (with `a = (e^{iθ_t} - e^{iθ_j}) b`); its covering radius is `‖a‖ / √3`, which is
the manuscript's `β_{jt}`.

* `disc_connected` (Lemma S2.3): any two lattice points in an open disc are joined inside the disc
  by steps in `S`.
* `exists_mem_disc_inter` (the lens argument in the proof of Theorem S1.4): if
  `‖a‖ / √3 + ‖a'‖ / 2 < W`, the discs of radius `W` about `y` and `y - a' s`, `s ∈ S`, contain a
  common lattice point of `a (ℤ + ℤ ω)`.
-/

namespace WTruncation

open Relation

/-- The lattice indices `m` with `‖a (m₁ + m₂ ω) - y‖ < W`. -/
def disc (a y : ℂ) (W : ℝ) : Set (ℤ × ℤ) := {m | ‖a * eis m - y‖ < W}

theorem norm_mul_eis_sub (a y : ℂ) (ha : a ≠ 0) (m : ℤ × ℤ) :
    ‖a * eis m - y‖ = ‖a‖ * ‖y / a - eis m‖ := by
  rw [← Complex.norm_mul, mul_sub, mul_div_cancel₀ _ ha, norm_sub_rev]

/-- A disc contains finitely many lattice points. -/
theorem finite_disc (a y : ℂ) (W : ℝ) (ha : a ≠ 0) : (disc a y W).Finite := by
  apply Set.Finite.subset (finite_eis_ball (y / a) (W / ‖a‖))
  intro m hm
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have h : ‖a‖ * ‖y / a - eis m‖ < W := by rw [← norm_mul_eis_sub a y ha]; exact hm
  show ‖y / a - eis m‖ ≤ W / ‖a‖
  rw [le_div_iff₀ hpos]
  linarith [mul_comm ‖a‖ ‖y / a - eis m‖]

/-- One step inside the disc. -/
def discStep (a y : ℂ) (W : ℝ) (u v : ℤ × ℤ) : Prop := u ∈ disc a y W ∧ v ∈ disc a y W ∧ v - u ∈ S

theorem discStep_symm (a y : ℂ) (W : ℝ) {u v : ℤ × ℤ} (h : discStep a y W u v) :
    discStep a y W v u := by
  obtain ⟨hu, hv, hs⟩ := h
  refine ⟨hv, hu, ?_⟩
  have := neg_mem_S hs
  rwa [neg_sub] at this

/-- Descent (proof of Lemma S2.3): from every lattice point of the disc, steps in `S` inside the
disc lead to a lattice point within the covering radius of the centre. -/
theorem exists_descent (a y : ℂ) (W : ℝ) (ha : a ≠ 0) {m : ℤ × ℤ} (hm : m ∈ disc a y W) :
    ∃ v, v ∈ disc a y W ∧ ReflTransGen (discStep a y W) m v ∧ ‖y / a - eis v‖ ^ 2 ≤ 1 / 3 := by
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hsub : {v | ReflTransGen (discStep a y W) m v} ⊆ disc a y W := by
    intro v hv
    cases hv with
    | refl => exact hm
    | tail _ hbc => exact hbc.2.1
  have hfin := (finite_disc a y W ha).subset hsub
  have hne : {v | ReflTransGen (discStep a y W) m v}.Nonempty := ⟨m, ReflTransGen.refl⟩
  obtain ⟨v, hv, hmin⟩ := Set.exists_min_image _ (fun v ↦ ‖y / a - eis v‖) hfin hne
  refine ⟨v, hsub hv, hv, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨s, hs, hlt⟩ := exists_step_closer (y / a) v hcon
  have hvd : ‖a * eis v - y‖ < W := hsub hv
  have hin : v + s ∈ disc a y W := by
    show ‖a * eis (v + s) - y‖ < W
    rw [norm_mul_eis_sub a y ha] at hvd ⊢
    have := mul_lt_mul_of_pos_left hlt hpos
    linarith
  have hstep : discStep a y W v (v + s) := ⟨hsub hv, hin, by rwa [add_sub_cancel_left]⟩
  have hmem : v + s ∈ {v | ReflTransGen (discStep a y W) m v} := ReflTransGen.tail hv hstep
  have := hmin (v + s) hmem
  linarith

/-- **Lemma S2.3.** Any two lattice points of the disc are joined by a finite sequence of lattice
points of the disc in which consecutive elements differ by an element of `S`. -/
theorem disc_connected (a y : ℂ) (W : ℝ) (ha : a ≠ 0) {m n : ℤ × ℤ} (hm : m ∈ disc a y W)
    (hn : n ∈ disc a y W) : ReflTransGen (discStep a y W) m n := by
  obtain ⟨v, hvd, hmv, hv⟩ := exists_descent a y W ha hm
  obtain ⟨v', hvd', hnv, hv'⟩ := exists_descent a y W ha hn
  have hvn : ReflTransGen (discStep a y W) v' n :=
    reflTransGen_reverse (fun _ _ h ↦ discStep_symm a y W h) hnv
  have hq : qf (v' - v) < 3 := by
    have h1 : ‖eis (v' - v)‖ ≤ ‖y / a - eis v‖ + ‖y / a - eis v'‖ := by
      have e : eis (v' - v) = (y / a - eis v) - (y / a - eis v') := by rw [eis_sub]; ring
      rw [e]
      exact norm_sub_le _ _
    have h2 : (qf (v' - v) : ℝ) < 3 := by
      rw [← sq_norm_eis]
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖y / a - eis v‖ - ‖y / a - eis v'‖)]
    exact_mod_cast h2
  rcases eq_zero_or_mem_S_of_qf_lt_three _ hq with h | h
  · have : v' = v := sub_eq_zero.mp h
    subst this
    exact hmv.trans hvn
  · exact (hmv.tail ⟨hvd, hvd', h⟩).trans hvn

/-- **Lens argument** (proof of Theorem S1.4). If `‖a‖ / √3 + ‖a'‖ / 2 < W`, then for every
`s ∈ S` the discs of radius `W` about `y` and about `y - a' s` contain a common lattice point of
`a (ℤ + ℤ ω)`. -/
theorem exists_mem_disc_inter (a a' y : ℂ) (W : ℝ) (ha : a ≠ 0) {s : ℤ × ℤ} (hs : s ∈ S)
    (hW : ‖a‖ / Real.sqrt 3 + ‖a'‖ / 2 < W) :
    ∃ m, m ∈ disc a y W ∧ m ∈ disc a (y - a' * eis s) W := by
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨m, hm⟩ := exists_eis_near ((y - a' * eis s / 2) / a)
  have hnear : ‖a * eis m - (y - a' * eis s / 2)‖ ≤ ‖a‖ / Real.sqrt 3 := by
    rw [norm_mul_eis_sub a _ ha]
    have h1 : ‖(y - a' * eis s / 2) / a - eis m‖ ≤ 1 / Real.sqrt 3 := by
      have h2 : ‖(y - a' * eis s / 2) / a - eis m‖ ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        simpa using hm
      have := abs_le_of_sq_le_sq h2 (by positivity)
      rwa [abs_of_nonneg (norm_nonneg _)] at this
    calc ‖a‖ * ‖(y - a' * eis s / 2) / a - eis m‖ ≤ ‖a‖ * (1 / Real.sqrt 3) :=
          mul_le_mul_of_nonneg_left h1 hpos.le
      _ = ‖a‖ / Real.sqrt 3 := by ring
  have hhalf : ‖a' * eis s / 2‖ = ‖a'‖ / 2 := by
    rw [Complex.norm_div, Complex.norm_mul, norm_eis_of_mem_S hs]
    simp
  refine ⟨m, ?_, ?_⟩
  · show ‖a * eis m - y‖ < W
    have e : a * eis m - y = (a * eis m - (y - a' * eis s / 2)) - a' * eis s / 2 := by ring
    rw [e]
    have := norm_sub_le (a * eis m - (y - a' * eis s / 2)) (a' * eis s / 2)
    linarith
  · show ‖a * eis m - (y - a' * eis s)‖ < W
    have e : a * eis m - (y - a' * eis s)
        = (a * eis m - (y - a' * eis s / 2)) + a' * eis s / 2 := by ring
    rw [e]
    have := norm_add_le (a * eis m - (y - a' * eis s / 2)) (a' * eis s / 2)
    linarith

end WTruncation
