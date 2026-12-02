import WTruncation.Labels
import WTruncation.Rings
import WTruncation.Count
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The entry bound (eq. (entry) of the addendum) for operators on the labels

`ℋ` has a Hilbert basis `b` indexed by the labels `Ω`; `D` (intralayer part) and `V` (interlayer
part) are bounded self-adjoint operators, `‖V‖ ≤ h`. Two functions on the labels are given:
`dd x` (the Dirac distance of the label) and `zz x` (the length of the shifted momentum). The
hypotheses on the entries are the conclusions of Steps 1 to 3 of the proof:

* `D` joins only labels with the same `dd` and the same `zz`;
* a nonzero entry of `V` changes `dd` by at most the ring width `(W - W₀) / N`, and it changes
  `zz` by at most the ring width if one of the two labels has `zz < W`;
* `dd x = zz x` if `zz x < W`;
* (H1) in operator form: `‖(E - D) ψ‖ ≥ (2 + α) h ‖ψ‖` for `ψ` supported on the labels with
  `dd ≥ W₀`.

Results, with `entryBound α h ε N = 5 (ε⁻¹ exp(-α² h² / (8 ε²)) + h² ε⁻³ (2 / (2 + α))^(2 ⌈N/2⌉))`:

* `entry_window` (`χ = 1`): for a label `x₀` with `zz x₀ < W`, the entries at `x₀` of
  `δ_ε(E - (D + V))` and of `δ_ε(E - P_W (D + V) P_W)` differ by at most `entryBound`, where `P_W`
  is the projection onto the window `{zz < W}`.
* `entry_outside` (`χ = 0`): for a label `x₀` with `dd x₀ ≥ W`, the entry at `x₀` of
  `δ_ε(E - (D + V))` is at most `entryBound`.
* `entry_trivial`: both bounds for `N = 0`, without any hypothesis on the entries.
-/

namespace WTruncation

open scoped InnerProductSpace

open Complex

section Constants

theorem exp_half_lt : Real.exp (1 / 2) < 1.64873 := by
  have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.exp_pos (1 / 2 : ℝ)
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith

theorem sqrt_two_pi_ge : (2.5066 : ℝ) ≤ √(2 * Real.pi) := by
  rw [Real.le_sqrt' (by norm_num)]
  have := Real.pi_gt_d6
  norm_num
  linarith

theorem const_exp_div_pi : Real.exp (1 / 2) / Real.pi ≤ 0.52481 := by
  rw [div_le_iff₀ Real.pi_pos]
  have h1 := exp_half_lt
  have h2 := Real.pi_gt_d6
  linarith

theorem const_inv_sqrt : 1 / √(2 * Real.pi) ≤ 0.39895 := by
  have h1 := sqrt_two_pi_ge
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- The right side of eq. (entry) of the addendum, with the constant `c = 5`. -/
noncomputable def entryBound (α h ε : ℝ) (N : ℕ) : ℝ :=
  5 * (1 / ε * Real.exp (-(α ^ 2 * h ^ 2) / (8 * ε ^ 2))
    + h ^ 2 / ε ^ 3 * (2 / (2 + α)) ^ (2 * ((N + 1) / 2)))

theorem entryBound_nonneg {α h ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (N : ℕ) :
    0 ≤ entryBound α h ε N := by
  unfold entryBound
  positivity

theorem inv_le_sq_div_cube {h ε : ℝ} (hε : 0 < ε) (hεh : ε ≤ h) : 1 / ε ≤ h ^ 2 / ε ^ 3 := by
  rw [div_le_div_iff₀ hε (by positivity)]
  nlinarith [mul_le_mul hεh hεh hε.le (hε.le.trans hεh), pow_pos hε 3]

/-- The constants of Step 6. -/
theorem step6_arith {α h ε : ℝ} (hα : 0 < α) (hh : 0 < h) (hε : 0 < ε) {N k : ℕ}
    (hk : k ≤ N / 2) :
    Real.exp (1 / 2) / Real.pi
        * ((1 / ε) ^ 2 * (1 / ε) * h ^ 2 * (h / ((2 + α) * h - α * h / 2 - h)) ^ (2 * (N - k)))
      + 4 * Real.exp (1 / 2) / Real.pi * (1 / ε) * Real.exp (-((α * h / 2) ^ 2) / (2 * ε ^ 2))
      ≤ entryBound α h ε N := by
  have hden : (2 + α) * h - α * h / 2 - h = (2 + α) * h / 2 := by ring
  have hq : h / ((2 + α) * h / 2) = 2 / (2 + α) := by field_simp
  have hexp : -((α * h / 2) ^ 2) / (2 * ε ^ 2) = -(α ^ 2 * h ^ 2) / (8 * ε ^ 2) := by
    field_simp
    ring
  rw [hden, hq, hexp]
  set ex : ℝ := Real.exp (-(α ^ 2 * h ^ 2) / (8 * ε ^ 2)) with hex
  have hex0 : 0 ≤ ex := (Real.exp_pos _).le
  have hq0 : (0 : ℝ) ≤ 2 / (2 + α) := by positivity
  have hX : (1 / ε) ^ 2 * (1 / ε) * h ^ 2 * (2 / (2 + α)) ^ (2 * (N - k))
      ≤ h ^ 2 / ε ^ 3 * (2 / (2 + α)) ^ (2 * ((N + 1) / 2)) := by
    have e : (1 / ε) ^ 2 * (1 / ε) * h ^ 2 = h ^ 2 / ε ^ 3 := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (decay_le_of_le_half α hα hk) (by positivity)
  have c1 := const_exp_div_pi
  have t1 := mul_le_mul c1 hX (by positivity) (by norm_num : (0 : ℝ) ≤ 0.52481)
  have hY : 0 ≤ 1 / ε * ex := by positivity
  have t2 : 4 * Real.exp (1 / 2) / Real.pi * (1 / ε) * ex ≤ 4 * 0.52481 * (1 / ε * ex) := by
    have : 4 * Real.exp (1 / 2) / Real.pi * (1 / ε) * ex
        = 4 * (Real.exp (1 / 2) / Real.pi) * (1 / ε * ex) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) hY
  have hX0 : 0 ≤ h ^ 2 / ε ^ 3 * (2 / (2 + α)) ^ (2 * ((N + 1) / 2)) := by positivity
  unfold entryBound
  linarith

/-- The constants of Step 7: one of the two entries. -/
theorem step7_arith {α h ε : ℝ} (hα : 0 < α) (hh : 0 < h) (hε : 0 < ε) (hεh : ε ≤ h)
    {N k : ℕ} (hk : N / 2 < k) :
    1 / (ε * √(2 * Real.pi)) * Real.exp (-(((2 + α) * h - h) ^ 2) / (2 * ε ^ 2))
      + (Real.exp (1 / 2) / Real.pi
          * (1 / ε * h ^ 2 * (1 / ((2 + α) * h - α * h / 2 - h)) ^ 2
            * (h / ((2 + α) * h - α * h / 2 - h)) ^ (2 * (k - 1)))
        + 4 * Real.exp (1 / 2) / Real.pi * (1 / ε)
          * Real.exp (-((α * h / 2) ^ 2) / (2 * ε ^ 2)))
      ≤ entryBound α h ε N / 2 := by
  have hk1 : 1 ≤ k := by omega
  have hden : (2 + α) * h - α * h / 2 - h = (2 + α) * h / 2 := by ring
  have hq : h / ((2 + α) * h / 2) = 2 / (2 + α) := by field_simp
  have hexp : -((α * h / 2) ^ 2) / (2 * ε ^ 2) = -(α ^ 2 * h ^ 2) / (8 * ε ^ 2) := by
    field_simp
    ring
  set ex : ℝ := Real.exp (-(α ^ 2 * h ^ 2) / (8 * ε ^ 2)) with hex
  have hex0 : 0 ≤ ex := (Real.exp_pos _).le
  have hq0 : (0 : ℝ) ≤ 2 / (2 + α) := by positivity
  -- the middle term
  have hA : 1 / ε * h ^ 2 * (1 / ((2 + α) * h / 2)) ^ 2 * (h / ((2 + α) * h / 2)) ^ (2 * (k - 1))
      = 1 / ε * (2 / (2 + α)) ^ (2 * k) := by
    have e1 : h ^ 2 * (1 / ((2 + α) * h / 2)) ^ 2 = (h / ((2 + α) * h / 2)) ^ 2 := by
      field_simp
    have e2 : 2 + 2 * (k - 1) = 2 * k := by omega
    rw [mul_assoc (1 / ε), e1, mul_assoc, ← pow_add, e2, hq]
  have hA2 : 1 / ε * (2 / (2 + α)) ^ (2 * k)
      ≤ h ^ 2 / ε ^ 3 * (2 / (2 + α)) ^ (2 * ((N + 1) / 2)) :=
    mul_le_mul (inv_le_sq_div_cube hε hεh) (decay_le_of_half_lt α hα hk) (by positivity)
      (by positivity)
  -- the first term
  have he1 : Real.exp (-(((2 + α) * h - h) ^ 2) / (2 * ε ^ 2)) ≤ ex := by
    rw [hex, Real.exp_le_exp]
    have e : -(((2 + α) * h - h) ^ 2) / (2 * ε ^ 2)
        = -(4 * ((1 + α) * h) ^ 2) / (8 * ε ^ 2) := by
      field_simp
      ring
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg h, mul_nonneg hα.le (sq_nonneg h), sq_nonneg (α * h)]
  have hc0 : 1 / (ε * √(2 * Real.pi)) ≤ 0.39895 * (1 / ε) := by
    have : 1 / (ε * √(2 * Real.pi)) = 1 / √(2 * Real.pi) * (1 / ε) := by
      rw [one_div_mul_one_div, mul_comm]
    rw [this]
    exact mul_le_mul_of_nonneg_right const_inv_sqrt (by positivity)
  have t0 : 1 / (ε * √(2 * Real.pi)) * Real.exp (-(((2 + α) * h - h) ^ 2) / (2 * ε ^ 2))
      ≤ 0.39895 * (1 / ε) * ex :=
    mul_le_mul hc0 he1 (Real.exp_pos _).le (by positivity)
  have c1 := const_exp_div_pi
  have t1 := mul_le_mul c1 hA2 (by positivity) (by norm_num : (0 : ℝ) ≤ 0.52481)
  have hY : 0 ≤ 1 / ε * ex := by positivity
  have t2 : 4 * Real.exp (1 / 2) / Real.pi * (1 / ε) * ex ≤ 4 * 0.52481 * (1 / ε * ex) := by
    have : 4 * Real.exp (1 / 2) / Real.pi * (1 / ε) * ex
        = 4 * (Real.exp (1 / 2) / Real.pi) * (1 / ε * ex) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) hY
  have hX0 : 0 ≤ h ^ 2 / ε ^ 3 * (2 / (2 + α)) ^ (2 * ((N + 1) / 2)) := by positivity
  rw [hden, hA, hexp]
  unfold entryBound
  linarith

end Constants

section Rings

variable {Ω : Type*} {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
  {b : HilbertBasis Ω ℂ ℋ} {D V : ℋ →L[ℂ] ℋ} {dd zz : Ω → ℝ} {W₀ W η E h ε α : ℝ} {N : ℕ}

/-- The labels of ring `m` with respect to the radius function `r` (window rings). -/
def ringSet (r : Ω → ℝ) (W₀ W : ℝ) (N m : ℕ) : Set Ω := {x | InRing W₀ W N m (r x)}

/-- The rings that cover all labels (selection rings): ring `N + 1` is `{W ≤ r}`. -/
def selSet (r : Ω → ℝ) (W₀ W : ℝ) (N m : ℕ) : Set Ω :=
  {x | InRing W₀ W N m (r x) ∨ (m = N + 1 ∧ W ≤ r x)}

theorem ringSet_disjoint (r : Ω → ℝ) (hw : 0 ≤ (W - W₀) / N) :
    ∀ i j, i ≠ j → Disjoint (ringSet r W₀ W N i) (ringSet r W₀ W N j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hi hj
  exact hij (inRing_unique hw hi hj)

theorem selSet_disjoint (r : Ω → ℝ) (hN : N ≠ 0) (hw : 0 ≤ (W - W₀) / N) :
    ∀ i j, i ≠ j → Disjoint (selSet r W₀ W N i) (selSet r W₀ W N j) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro x (hi | ⟨hi, hi'⟩) (hj | ⟨hj, hj'⟩)
  · exact hij (inRing_unique hw hi hj)
  · exact absurd (lt_of_inRing hN hw hi) (not_lt.mpr hj')
  · exact absurd (lt_of_inRing hN hw hj) (not_lt.mpr hi')
  · exact hij (hi.trans hj.symm)

theorem iUnion_ringSet (r : Ω → ℝ) (hN : N ≠ 0) (hw : 0 ≤ (W - W₀) / N) :
    (⋃ m ∈ Finset.Ico 0 (N + 1), ringSet r W₀ W N m) = {x | r x < W} := by
  refine Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨m, _, hm⟩ := Set.mem_iUnion₂.mp hx
    exact lt_of_inRing hN hw hm
  · obtain ⟨m, hm⟩ := exists_inRing (W₀ := W₀) (N := N) hN hx
    exact Set.mem_iUnion₂.mpr
      ⟨m, Finset.mem_Ico.mpr ⟨Nat.zero_le _, Nat.lt_succ_of_le hm.1⟩, hm⟩

theorem iUnion_selSet (r : Ω → ℝ) (hN : N ≠ 0) :
    (⋃ m ∈ Finset.Ico 0 (N + 1 + 1), selSet r W₀ W N m) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  by_cases hx : r x < W
  · obtain ⟨m, hm⟩ := exists_inRing (W₀ := W₀) (N := N) hN hx
    exact Set.mem_iUnion₂.mpr
      ⟨m, Finset.mem_Ico.mpr ⟨Nat.zero_le _, by have := hm.1; omega⟩, Or.inl hm⟩
  · exact Set.mem_iUnion₂.mpr
      ⟨N + 1, Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩, Or.inr ⟨rfl, not_lt.mp hx⟩⟩

theorem iUnion_ringSet_subset (hN : N ≠ 0) (hw : 0 ≤ (W - W₀) / N)
    (hzd : ∀ x, zz x < W → dd x = zz x) :
    (⋃ m ∈ Finset.Ico 1 (N + 1), ringSet zz W₀ W N m) ⊆ {x | W₀ ≤ dd x} := by
  intro x hx
  obtain ⟨m, hm1, hm⟩ := Set.mem_iUnion₂.mp hx
  have h1 : m ≠ 0 := by
    have := (Finset.mem_Ico.mp hm1).1
    omega
  show W₀ ≤ dd x
  rw [hzd x (lt_of_inRing hN hw hm)]
  exact le_of_inRing hw hm h1

theorem iUnion_selSet_subset (hw : 0 ≤ (W - W₀) / N) (hW : W₀ ≤ W) :
    (⋃ m ∈ Finset.Ico 1 (N + 1 + 1), selSet dd W₀ W N m) ⊆ {x | W₀ ≤ dd x} := by
  intro x hx
  obtain ⟨m, hm1, hm⟩ := Set.mem_iUnion₂.mp hx
  have h1 : m ≠ 0 := by
    have := (Finset.mem_Ico.mp hm1).1
    omega
  rcases hm with hm | ⟨_, hm⟩
  · exact le_of_inRing hw hm h1
  · exact hW.trans hm

/-- The selection rings form a ring system. -/
theorem isRings_sel (hV : IsSelfAdjoint V) (hN : N ≠ 0) (hW : W₀ < W)
    (hDd : ∀ x y, ⟪b x, D (b y)⟫_ℂ ≠ 0 → dd x = dd y)
    (hVd : ∀ x y, ⟪b x, V (b y)⟫_ℂ ≠ 0 → |dd y - dd x| ≤ (W - W₀) / N)
    (hgap : ∀ ψ : ℋ, proj b {x | W₀ ≤ dd x} ψ = ψ → η * ‖ψ‖ ≤ ‖(E : ℂ) • ψ - D ψ‖) :
    IsRings (fun m ↦ proj b (selSet dd W₀ W N m)) (N + 1) D V η E := by
  have hw : 0 ≤ (W - W₀) / N := div_nonneg (sub_nonneg.mpr hW.le) (Nat.cast_nonneg N)
  have key : ∀ i j, i + 1 < j → j ≤ N + 1 → ∀ x ∈ selSet dd W₀ W N i,
      ∀ y ∈ selSet dd W₀ W N j, ⟪b x, V (b y)⟫_ℂ = 0 := by
    intro i j hij hj x hx y hy
    by_contra hne
    have hd := hVd x y hne
    rcases hx with hx | ⟨hx, _⟩
    · rcases hy with hy | ⟨_, hy⟩
      · have := (ring_adjacent hx hy hd).1
        omega
      · have := ring_outer hN hw hx hy (by linarith [(abs_le.mp hd).2])
        omega
    · omega
  refine ⟨fun i ↦ proj_isSelfAdjoint _, isOrthIdem_proj _ (selSet_disjoint dd hN hw), ?_, ?_, ?_⟩
  · intro i
    refine proj_comm fun x y hne ↦ ?_
    show (InRing W₀ W N i (dd x) ∨ _) ↔ (InRing W₀ W N i (dd y) ∨ _)
    rw [hDd x y hne]
  · intro i j hij hj
    refine ⟨proj_mul_mul_proj_eq_zero (key i j hij hj),
      proj_mul_mul_proj_eq_zero fun x hx y hy ↦ ?_⟩
    by_contra hne
    exact entry_symm hV hne (key i j hij hj y hy x hx)
  · intro ψ hψ
    have e := blk_proj (b := b) (fun m ↦ selSet dd W₀ W N m) (selSet_disjoint dd hN hw)
      (Finset.Ico 1 (N + 1 + 1))
    have hψ' : proj b (⋃ m ∈ Finset.Ico 1 (N + 1 + 1), selSet dd W₀ W N m) ψ = ψ := by
      rw [← e]
      exact hψ
    apply hgap
    rw [← hψ', ← mul_apply_eq_comp, proj_mul_proj_of_subset (iUnion_selSet_subset hw hW.le)]

/-- The window rings form a ring system. -/
theorem isRings_win (hV : IsSelfAdjoint V) (hN : N ≠ 0) (hW : W₀ < W)
    (hDz : ∀ x y, ⟪b x, D (b y)⟫_ℂ ≠ 0 → zz x = zz y)
    (hVz : ∀ x y, ⟪b x, V (b y)⟫_ℂ ≠ 0 → zz x < W → |zz y - zz x| ≤ (W - W₀) / N)
    (hzd : ∀ x, zz x < W → dd x = zz x)
    (hgap : ∀ ψ : ℋ, proj b {x | W₀ ≤ dd x} ψ = ψ → η * ‖ψ‖ ≤ ‖(E : ℂ) • ψ - D ψ‖) :
    IsRings (fun m ↦ proj b (ringSet zz W₀ W N m)) N D V η E := by
  have hw : 0 ≤ (W - W₀) / N := div_nonneg (sub_nonneg.mpr hW.le) (Nat.cast_nonneg N)
  have key : ∀ i j, i + 1 < j → j ≤ N → ∀ x ∈ ringSet zz W₀ W N i,
      ∀ y ∈ ringSet zz W₀ W N j, ⟪b x, V (b y)⟫_ℂ = 0 := by
    intro i j hij hj x hx y hy
    by_contra hne
    have hd := hVz x y hne (lt_of_inRing hN hw hx)
    have := (ring_adjacent hx hy hd).1
    omega
  refine ⟨fun i ↦ proj_isSelfAdjoint _, isOrthIdem_proj _ (ringSet_disjoint zz hw), ?_, ?_, ?_⟩
  · intro i
    refine proj_comm fun x y hne ↦ ?_
    show InRing W₀ W N i (zz x) ↔ InRing W₀ W N i (zz y)
    rw [hDz x y hne]
  · intro i j hij hj
    refine ⟨proj_mul_mul_proj_eq_zero (key i j hij hj),
      proj_mul_mul_proj_eq_zero fun x hx y hy ↦ ?_⟩
    by_contra hne
    exact entry_symm hV hne (key i j hij hj y hy x hx)
  · intro ψ hψ
    have e := blk_proj (b := b) (fun m ↦ ringSet zz W₀ W N m) (ringSet_disjoint zz hw)
      (Finset.Ico 1 (N + 1))
    have hψ' : proj b (⋃ m ∈ Finset.Ico 1 (N + 1), ringSet zz W₀ W N m) ψ = ψ := by
      rw [← e]
      exact hψ
    apply hgap
    rw [← hψ', ← mul_apply_eq_comp,
      proj_mul_proj_of_subset (iUnion_ringSet_subset hN hw hzd)]

/-- The window rings add up to the projection onto the window. -/
theorem seg_win (hN : N ≠ 0) (hw : 0 ≤ (W - W₀) / N) :
    seg (fun m ↦ proj b (ringSet zz W₀ W N m)) 0 (N + 1) = proj b {x | zz x < W} := by
  have e := blk_proj (b := b) (fun m ↦ ringSet zz W₀ W N m) (ringSet_disjoint zz hw)
    (Finset.Ico 0 (N + 1))
  rw [iUnion_ringSet zz hN hw] at e
  exact e

/-- The selection rings add up to the identity. -/
theorem seg_sel (hN : N ≠ 0) (hw : 0 ≤ (W - W₀) / N) :
    seg (fun m ↦ proj b (selSet dd W₀ W N m)) 0 (N + 1 + 1) = 1 := by
  have e := blk_proj (b := b) (fun m ↦ selSet dd W₀ W N m) (selSet_disjoint dd hN hw)
    (Finset.Ico 0 (N + 1 + 1))
  rw [iUnion_selSet dd hN, proj_univ] at e
  exact e

/-- Only the last window ring is joined to the labels outside the window. -/
theorem win_out (hV : IsSelfAdjoint V) (hN : N ≠ 0) (hW : W₀ < W)
    (hVz : ∀ x y, ⟪b x, V (b y)⟫_ℂ ≠ 0 → zz x < W → |zz y - zz x| ≤ (W - W₀) / N) :
    ∀ i < N, proj b (ringSet zz W₀ W N i) * V
          * (1 - seg (fun m ↦ proj b (ringSet zz W₀ W N m)) 0 (N + 1)) = 0
      ∧ (1 - seg (fun m ↦ proj b (ringSet zz W₀ W N m)) 0 (N + 1)) * V
          * proj b (ringSet zz W₀ W N i) = 0 := by
  have hw : 0 ≤ (W - W₀) / N := div_nonneg (sub_nonneg.mpr hW.le) (Nat.cast_nonneg N)
  intro i hi
  rw [seg_win hN hw, ← proj_compl]
  have key : ∀ x ∈ ringSet zz W₀ W N i, ∀ y ∈ {x | zz x < W}ᶜ, ⟪b x, V (b y)⟫_ℂ = 0 := by
    intro x hx y hy
    by_contra hne
    have hd := hVz x y hne (lt_of_inRing hN hw hx)
    have := ring_outer hN hw hx (not_lt.mp hy) (by linarith [(abs_le.mp hd).2])
    omega
  refine ⟨proj_mul_mul_proj_eq_zero key, proj_mul_mul_proj_eq_zero fun x hx y hy ↦ ?_⟩
  by_contra hne
  exact entry_symm hV hne (key y hy x hx)

/-- **Eq. (entry), `χ = 1`.** The zero label `x₀` lies in the window. -/
theorem entry_window (hD : IsSelfAdjoint D) (hV : IsSelfAdjoint V) (hVh : ‖V‖ ≤ h) (hh : 0 < h)
    (hε : 0 < ε) (hεh : ε ≤ h) (hα : 0 < α) (hN : N ≠ 0) (hW : W₀ < W)
    (hDd : ∀ x y, ⟪b x, D (b y)⟫_ℂ ≠ 0 → dd x = dd y)
    (hDz : ∀ x y, ⟪b x, D (b y)⟫_ℂ ≠ 0 → zz x = zz y)
    (hVd : ∀ x y, ⟪b x, V (b y)⟫_ℂ ≠ 0 → |dd y - dd x| ≤ (W - W₀) / N)
    (hVz : ∀ x y, ⟪b x, V (b y)⟫_ℂ ≠ 0 → zz x < W → |zz y - zz x| ≤ (W - W₀) / N)
    (hzd : ∀ x, zz x < W → dd x = zz x)
    (hgap : ∀ ψ : ℋ, proj b {x | W₀ ≤ dd x} ψ = ψ →
      (2 + α) * h * ‖ψ‖ ≤ ‖(E : ℂ) • ψ - D ψ‖)
    {x₀ : Ω} (hx₀ : zz x₀ < W) :
    ‖⟪b x₀, cfc (gaussC ε E) (D + V) (b x₀)⟫_ℂ
        - ⟪b x₀, cfc (gaussC ε E)
            (proj b {x | zz x < W} * (D + V) * proj b {x | zz x < W}) (b x₀)⟫_ℂ‖
      ≤ entryBound α h ε N := by
  have hw : 0 ≤ (W - W₀) / N := div_nonneg (sub_nonneg.mpr hW.le) (Nat.cast_nonneg N)
  obtain ⟨k, hk⟩ := exists_inRing (W₀ := W₀) (N := N) hN hx₀
  have hkN : k ≤ N := hk.1
  have hRw := isRings_win (b := b) (D := D) hV hN hW hDz hVz hzd hgap
  have hRs := isRings_sel (b := b) (D := D) hV hN hW hDd hVd hgap
  have hρ : 0 ≤ α * h / 2 := by positivity
  have hg : 0 < (2 + α) * h - α * h / 2 - h := by
    have : (2 + α) * h - α * h / 2 - h = (1 + α / 2) * h := by ring
    rw [this]
    positivity
  have hεη : 2 * ε ≤ (2 + α) * h := by nlinarith [mul_pos hα hh]
  by_cases hk2 : k ≤ N / 2
  · have s6 := step6_function hRw hD hV hVh hε hρ hg hεη (win_out hV hN hW hVz) hkN
    rw [seg_win hN hw] at s6
    have e : ⟪b x₀, cfc (gaussC ε E) (D + V) (b x₀)⟫_ℂ
        - ⟪b x₀, cfc (gaussC ε E)
            (proj b {x | zz x < W} * (D + V) * proj b {x | zz x < W}) (b x₀)⟫_ℂ
        = ⟪b x₀, (cfc (gaussC ε E) (D + V) - cfc (gaussC ε E)
            (proj b {x | zz x < W} * (D + V) * proj b {x | zz x < W})) (b x₀)⟫_ℂ := by
      rw [sub_apply, inner_sub_right]
    rw [e]
    exact (norm_entry_le (U := ringSet zz W₀ W N k) hk _).trans
      (s6.trans (step6_arith hα hh hε hk2))
  · have hk1 : 1 ≤ k := by omega
    have s7s := step7_function hRs hD hV hVh hε hρ hg hεη hk1 (by omega : k ≤ N + 1)
    rw [seg_sel hN hw, one_mul, mul_one] at s7s
    have s7w := step7_function hRw hD hV hVh hε hρ hg hεη hk1 hkN
    rw [seg_win hN hw] at s7w
    have hks : x₀ ∈ selSet dd W₀ W N k := by
      refine Or.inl ?_
      rw [hzd x₀ hx₀]
      exact hk
    have a7 := step7_arith (N := N) hα hh hε hεh (not_le.mp hk2)
    calc _ ≤ ‖⟪b x₀, cfc (gaussC ε E) (D + V) (b x₀)⟫_ℂ‖
          + ‖⟪b x₀, cfc (gaussC ε E)
            (proj b {x | zz x < W} * (D + V) * proj b {x | zz x < W}) (b x₀)⟫_ℂ‖ :=
          norm_sub_le _ _
      _ ≤ entryBound α h ε N / 2 + entryBound α h ε N / 2 :=
          add_le_add ((norm_entry_le hks _).trans (s7s.trans a7))
            ((norm_entry_le (U := ringSet zz W₀ W N k) hk _).trans (s7w.trans a7))
      _ = entryBound α h ε N := by ring

/-- **Eq. (entry), `χ = 0`.** The zero label `x₀` has Dirac distance at least `W`. -/
theorem entry_outside (hD : IsSelfAdjoint D) (hV : IsSelfAdjoint V) (hVh : ‖V‖ ≤ h)
    (hh : 0 < h) (hε : 0 < ε) (hεh : ε ≤ h) (hα : 0 < α) (hN : N ≠ 0) (hW : W₀ < W)
    (hDd : ∀ x y, ⟪b x, D (b y)⟫_ℂ ≠ 0 → dd x = dd y)
    (hVd : ∀ x y, ⟪b x, V (b y)⟫_ℂ ≠ 0 → |dd y - dd x| ≤ (W - W₀) / N)
    (hgap : ∀ ψ : ℋ, proj b {x | W₀ ≤ dd x} ψ = ψ →
      (2 + α) * h * ‖ψ‖ ≤ ‖(E : ℂ) • ψ - D ψ‖)
    {x₀ : Ω} (hx₀ : W ≤ dd x₀) :
    ‖⟪b x₀, cfc (gaussC ε E) (D + V) (b x₀)⟫_ℂ‖ ≤ entryBound α h ε N := by
  have hw : 0 ≤ (W - W₀) / N := div_nonneg (sub_nonneg.mpr hW.le) (Nat.cast_nonneg N)
  have hRs := isRings_sel (b := b) (D := D) hV hN hW hDd hVd hgap
  have hρ : 0 ≤ α * h / 2 := by positivity
  have hg : 0 < (2 + α) * h - α * h / 2 - h := by
    have : (2 + α) * h - α * h / 2 - h = (1 + α / 2) * h := by ring
    rw [this]
    positivity
  have hεη : 2 * ε ≤ (2 + α) * h := by nlinarith [mul_pos hα hh]
  have s7s := step7_function hRs hD hV hVh hε hρ hg hεη (by omega : 1 ≤ N + 1) le_rfl
  rw [seg_sel hN hw, one_mul, mul_one] at s7s
  have hks : x₀ ∈ selSet dd W₀ W N (N + 1) := Or.inr ⟨rfl, hx₀⟩
  have a7 := step7_arith (N := N) (k := N + 1) hα hh hε hεh (by omega)
  have h0 := entryBound_nonneg (h := h) hα hε N
  exact ((norm_entry_le hks _).trans (s7s.trans a7)).trans (by linarith)

/-- An entry of `δ_ε(E - A)` is at most `1 / (ε √(2π))`. -/
theorem norm_entry_gaussC_le {A : ℋ →L[ℂ] ℋ} (hA : IsSelfAdjoint A) (hε : 0 < ε) (E : ℝ)
    (x : Ω) : ‖⟪b x, cfc (gaussC ε E) A (b x)⟫_ℂ‖ ≤ 1 / (ε * √(2 * Real.pi)) := by
  have hb : ‖b x‖ = 1 := b.orthonormal.1 x
  calc ‖⟪b x, cfc (gaussC ε E) A (b x)⟫_ℂ‖ ≤ ‖b x‖ * ‖cfc (gaussC ε E) A (b x)‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖b x‖ * (‖cfc (gaussC ε E) A‖ * ‖b x‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖cfc (gaussC ε E) A‖ := by rw [hb, one_mul, mul_one]
    _ ≤ _ := norm_cfc_gaussC_le_const hA hε E

/-- **Eq. (entry) for `N = 0`**: the trivial bound, for two arbitrary self-adjoint operators and
`χ ∈ {0, 1}`. -/
theorem entry_trivial {A₁ A₂ : ℋ →L[ℂ] ℋ} (h₁ : IsSelfAdjoint A₁) (h₂ : IsSelfAdjoint A₂)
    (hε : 0 < ε) (hεh : ε ≤ h) (E : ℝ) (x : Ω) {χ : ℝ} (hχ : |χ| ≤ 1) :
    ‖⟪b x, cfc (gaussC ε E) A₁ (b x)⟫_ℂ - (χ : ℂ) * ⟪b x, cfc (gaussC ε E) A₂ (b x)⟫_ℂ‖
      ≤ entryBound α h ε 0 := by
  have e1 := norm_entry_gaussC_le (b := b) h₁ hε E x
  have e2 := norm_entry_gaussC_le (b := b) h₂ hε E x
  have hc : 1 / (ε * √(2 * Real.pi)) ≤ 0.39895 * (1 / ε) := by
    have : 1 / (ε * √(2 * Real.pi)) = 1 / √(2 * Real.pi) * (1 / ε) := by
      rw [one_div_mul_one_div, mul_comm]
    rw [this]
    exact mul_le_mul_of_nonneg_right const_inv_sqrt (by positivity)
  have h3 : ‖(χ : ℂ) * ⟪b x, cfc (gaussC ε E) A₂ (b x)⟫_ℂ‖ ≤ 1 / (ε * √(2 * Real.pi)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |χ| * ‖⟪b x, cfc (gaussC ε E) A₂ (b x)⟫_ℂ‖
        ≤ 1 * ‖⟪b x, cfc (gaussC ε E) A₂ (b x)⟫_ℂ‖ :=
          mul_le_mul_of_nonneg_right hχ (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact e2
  have h4 := inv_le_sq_div_cube hε hεh
  have h5 : 0 ≤ 1 / ε * Real.exp (-(α ^ 2 * h ^ 2) / (8 * ε ^ 2)) := by positivity
  have h6 : (0 : ℝ) < 1 / ε := by positivity
  have hpow : (2 / (2 + α)) ^ (2 * ((0 + 1) / 2)) = 1 := by norm_num
  refine (norm_sub_le _ _).trans ?_
  unfold entryBound
  rw [hpow, mul_one]
  linarith

end Rings

end WTruncation
