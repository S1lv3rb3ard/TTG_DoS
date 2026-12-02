import Mathlib.Logic.Relation
import WTruncation.Eisenstein

/-!
# `(μ, d)`-paths and reachability (Definition S1.1)

* `Reach X d μ x` is the manuscript's `𝒞_x^μ(X, d)`: the set of `y` for which there is a finite
  sequence `z 0, …, z n` in `X` with `z 0 = x`, `z n = y` and `d (z (t+1)) (z t) ≤ μ`.
* `mem_reach_iff` expresses it through the reflexive transitive closure of one step.
* `mem_of_closed_S`: a subset of `ℤ²` that is nonempty and closed under adding the elements of
  `S = {±e₁, ±e₂, ±(e₁ + e₂)}` is all of `ℤ²`.
-/

namespace WTruncation

open Relation

/-- `𝒞_x^μ(X, d)`: the points of `X` joined to `x` by a `(μ, d)`-path in `X`. -/
def Reach {α : Type*} (X : Set α) (d : α → α → ℝ) (μ : ℝ) (x : α) : Set α :=
  {y | ∃ (n : ℕ) (z : ℕ → α), z 0 = x ∧ z n = y ∧ (∀ t ≤ n, z t ∈ X) ∧
    ∀ t < n, d (z (t + 1)) (z t) ≤ μ}

/-- The reflexive transitive closure of `r` relates `x` to `y` exactly when a finite sequence of
`r`-steps leads from `x` to `y`. -/
theorem reflTransGen_iff_seq {α : Type*} (r : α → α → Prop) (x y : α) :
    ReflTransGen r x y ↔
      ∃ (n : ℕ) (z : ℕ → α), z 0 = x ∧ z n = y ∧ ∀ t < n, r (z t) (z (t + 1)) := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, fun _ ↦ x, rfl, rfl, by simp⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, z, h0, hn, hz⟩ := ih
      refine ⟨n + 1, fun t ↦ if t ≤ n then z t else c, by simp [h0], by simp, ?_⟩
      intro t ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
      · have h1 : t ≤ n := h.le
        have h2 : t + 1 ≤ n := h
        simp only [h1, h2, ite_true]
        exact hz t h
      · subst h
        simp [hn, hbc]
  · rintro ⟨n, z, h0, hn, hz⟩
    subst h0 hn
    induction n with
    | zero => exact ReflTransGen.refl
    | succ n ih =>
      exact ReflTransGen.tail (ih fun t ht ↦ hz t (Nat.lt_succ_of_lt ht)) (hz n (Nat.lt_succ_self n))

/-- For a symmetric step, a sequence of steps can be reversed. -/
theorem reflTransGen_reverse {α : Type*} {r : α → α → Prop} (hr : ∀ u v, r u v → r v u) {x y : α}
    (h : ReflTransGen r x y) : ReflTransGen r y x := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head (hr _ _ hbc) ih

/-- Reachability through the reflexive transitive closure of one step. -/
theorem mem_reach_iff {α : Type*} (X : Set α) (d : α → α → ℝ) (μ : ℝ) (x y : α) :
    y ∈ Reach X d μ x ↔ x ∈ X ∧ ReflTransGen (fun a b ↦ b ∈ X ∧ d b a ≤ μ) x y := by
  constructor
  · rintro ⟨n, z, h0, hn, hX, hd⟩
    refine ⟨h0 ▸ hX 0 (Nat.zero_le n), ?_⟩
    exact (reflTransGen_iff_seq _ x y).mpr ⟨n, z, h0, hn, fun t ht ↦ ⟨hX (t + 1) ht, hd t ht⟩⟩
  · rintro ⟨hx, h⟩
    obtain ⟨n, z, h0, hn, hz⟩ := (reflTransGen_iff_seq _ x y).mp h
    refine ⟨n, z, h0, hn, ?_, fun t ht ↦ (hz t ht).2⟩
    intro t ht
    cases t with
    | zero => rw [h0]; exact hx
    | succ t => exact (hz t ht).1

/-- The starting point is reachable if it belongs to the set. -/
theorem self_mem_reach {α : Type*} {X : Set α} (d : α → α → ℝ) (μ : ℝ) {x : α} (hx : x ∈ X) :
    x ∈ Reach X d μ x :=
  (mem_reach_iff X d μ x x).mpr ⟨hx, ReflTransGen.refl⟩

/-- Reachable points belong to the set. -/
theorem reach_subset {α : Type*} (X : Set α) (d : α → α → ℝ) (μ : ℝ) (x : α) :
    Reach X d μ x ⊆ X := by
  rintro y ⟨n, z, -, hn, hX, -⟩
  exact hn ▸ hX n le_rfl

/-- Reachability is monotone in the set. -/
theorem reach_mono {α : Type*} {X Y : Set α} (h : X ⊆ Y) (d : α → α → ℝ) (μ : ℝ) (x : α) :
    Reach X d μ x ⊆ Reach Y d μ x := by
  rintro y ⟨n, z, h0, hn, hX, hd⟩
  exact ⟨n, z, h0, hn, fun t ht ↦ h (hX t ht), hd⟩

/-- A subset of `ℤ²` that contains a point and is closed under adding the elements of `S` is all
of `ℤ²` ("since `e₁, e₂ ∈ S`", proof of Theorem S1.4). -/
theorem mem_of_closed_S (T : Set (ℤ × ℤ)) (m₀ : ℤ × ℤ) (h0 : m₀ ∈ T)
    (hT : ∀ n ∈ T, ∀ s ∈ S, n + s ∈ T) : ∀ n, n ∈ T := by
  have h1 : ∀ i : ℤ, (m₀.1 + i, m₀.2) ∈ T := by
    intro i
    induction i using Int.induction_on with
    | zero => simpa using h0
    | succ i ih =>
      have := hT _ ih (1, 0) (by simp [S])
      have e : ((m₀.1 + (i : ℤ), m₀.2) + (1, 0) : ℤ × ℤ) = (m₀.1 + ((i : ℤ) + 1), m₀.2) := by
        ext <;> simp; ring
      rwa [e] at this
    | pred i ih =>
      have := hT _ ih (-1, 0) (by simp [S])
      have e : ((m₀.1 + (-(i : ℤ)), m₀.2) + (-1, 0) : ℤ × ℤ) = (m₀.1 + (-(i : ℤ) - 1), m₀.2) := by
        ext <;> simp; ring
      rwa [e] at this
  have h2 : ∀ i j : ℤ, (m₀.1 + i, m₀.2 + j) ∈ T := by
    intro i j
    induction j using Int.induction_on with
    | zero => simpa using h1 i
    | succ j ih =>
      have := hT _ ih (0, 1) (by simp [S])
      have e : ((m₀.1 + i, m₀.2 + (j : ℤ)) + (0, 1) : ℤ × ℤ) = (m₀.1 + i, m₀.2 + ((j : ℤ) + 1)) := by
        ext <;> simp; ring
      rwa [e] at this
    | pred j ih =>
      have := hT _ ih (0, -1) (by simp [S])
      have e : ((m₀.1 + i, m₀.2 + (-(j : ℤ))) + (0, -1) : ℤ × ℤ)
          = (m₀.1 + i, m₀.2 + (-(j : ℤ) - 1)) := by
        ext <;> simp; ring
      rwa [e] at this
  intro n
  have := h2 (n.1 - m₀.1) (n.2 - m₀.2)
  simpa using this

end WTruncation
