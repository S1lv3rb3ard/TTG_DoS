import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Schur test (second inequality of Lemma 2.3)

For a kernel `K` whose absolute row sums are at most `C₁` and whose absolute column sums are at
most `C₂`, the bilinear form satisfies
`|∑_{x,y} conj(u_x) K_{xy} v_y|² ≤ C₁ C₂ (∑_x |u_x|²) (∑_y |v_y|²)`,
that is, the operator with the matrix `K` has norm at most `√(C₁ C₂)` on `ℓ²`. The statement is
for vectors supported on arbitrary finite sets `s`, `t`, which determines the operator norm.

* `schur_abs`: the inequality for the sums of absolute values.
* `schur_bilinear`: the inequality for the bilinear form.
* `schur_selfadjoint`: `C₁ = C₂ = C`, the case used for `Ĥ_q - Ĥ_q^τ` in the manuscript.
-/

namespace DosProofs

open Finset

variable {X Y : Type*}

/-- Schur test, absolute values. -/
theorem schur_abs (s : Finset X) (t : Finset Y) (K : X → Y → ℂ) (u : X → ℂ) (v : Y → ℂ)
    {C₁ C₂ : ℝ} (hrow : ∀ x ∈ s, ∑ y ∈ t, ‖K x y‖ ≤ C₁) (hcol : ∀ y ∈ t, ∑ x ∈ s, ‖K x y‖ ≤ C₂) :
    (∑ x ∈ s, ∑ y ∈ t, ‖u x‖ * ‖K x y‖ * ‖v y‖) ^ 2
      ≤ C₁ * C₂ * (∑ x ∈ s, ‖u x‖ ^ 2) * (∑ y ∈ t, ‖v y‖ ^ 2) := by
  have hCS : (∑ p ∈ s ×ˢ t, ‖u p.1‖ * ‖K p.1 p.2‖ * ‖v p.2‖) ^ 2
      ≤ (∑ p ∈ s ×ˢ t, ‖u p.1‖ ^ 2 * ‖K p.1 p.2‖) * ∑ p ∈ s ×ˢ t, ‖K p.1 p.2‖ * ‖v p.2‖ ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
      (fun _ _ ↦ le_of_eq (by ring))
  have h1 : ∑ p ∈ s ×ˢ t, ‖u p.1‖ ^ 2 * ‖K p.1 p.2‖ ≤ C₁ * ∑ x ∈ s, ‖u x‖ ^ 2 := by
    rw [sum_product, mul_sum]
    refine sum_le_sum fun x hx ↦ ?_
    dsimp only
    rw [← mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (hrow x hx) (by positivity)
  have h2 : ∑ p ∈ s ×ˢ t, ‖K p.1 p.2‖ * ‖v p.2‖ ^ 2 ≤ C₂ * ∑ y ∈ t, ‖v y‖ ^ 2 := by
    rw [sum_product_right, mul_sum]
    refine sum_le_sum fun y hy ↦ ?_
    dsimp only
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol y hy) (by positivity)
  have h1nn : 0 ≤ ∑ p ∈ s ×ˢ t, ‖u p.1‖ ^ 2 * ‖K p.1 p.2‖ :=
    sum_nonneg fun _ _ ↦ by positivity
  have h2nn : 0 ≤ ∑ p ∈ s ×ˢ t, ‖K p.1 p.2‖ * ‖v p.2‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ by positivity
  rw [← sum_product (s := s) (t := t) (f := fun p ↦ ‖u p.1‖ * ‖K p.1 p.2‖ * ‖v p.2‖)]
  calc (∑ p ∈ s ×ˢ t, ‖u p.1‖ * ‖K p.1 p.2‖ * ‖v p.2‖) ^ 2
      ≤ (∑ p ∈ s ×ˢ t, ‖u p.1‖ ^ 2 * ‖K p.1 p.2‖) * ∑ p ∈ s ×ˢ t, ‖K p.1 p.2‖ * ‖v p.2‖ ^ 2 := hCS
    _ ≤ (C₁ * ∑ x ∈ s, ‖u x‖ ^ 2) * (C₂ * ∑ y ∈ t, ‖v y‖ ^ 2) :=
        mul_le_mul h1 h2 h2nn (h1nn.trans h1)
    _ = C₁ * C₂ * (∑ x ∈ s, ‖u x‖ ^ 2) * (∑ y ∈ t, ‖v y‖ ^ 2) := by ring

/-- Schur test for the bilinear form `∑_{x,y} conj(u_x) K_{xy} v_y`. -/
theorem schur_bilinear (s : Finset X) (t : Finset Y) (K : X → Y → ℂ) (u : X → ℂ) (v : Y → ℂ)
    {C₁ C₂ : ℝ} (hrow : ∀ x ∈ s, ∑ y ∈ t, ‖K x y‖ ≤ C₁) (hcol : ∀ y ∈ t, ∑ x ∈ s, ‖K x y‖ ≤ C₂) :
    ‖∑ x ∈ s, ∑ y ∈ t, (starRingEnd ℂ) (u x) * K x y * v y‖ ^ 2
      ≤ C₁ * C₂ * (∑ x ∈ s, ‖u x‖ ^ 2) * (∑ y ∈ t, ‖v y‖ ^ 2) := by
  have hle : ‖∑ x ∈ s, ∑ y ∈ t, (starRingEnd ℂ) (u x) * K x y * v y‖
      ≤ ∑ x ∈ s, ∑ y ∈ t, ‖u x‖ * ‖K x y‖ * ‖v y‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ ↦ (norm_sum_le _ _).trans ?_)
    refine le_of_eq (sum_congr rfl fun y _ ↦ ?_)
    rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_conj]
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (schur_abs s t K u v hrow hcol)

/-- Schur test with equal row and column bounds, as for a self-adjoint kernel:
`|⟨u, K v⟩| ≤ C ‖u‖ ‖v‖` in squared form. -/
theorem schur_selfadjoint (s : Finset X) (K : X → X → ℂ) (u v : X → ℂ) {C : ℝ}
    (hK : ∀ x y, K y x = (starRingEnd ℂ) (K x y)) (hrow : ∀ x ∈ s, ∑ y ∈ s, ‖K x y‖ ≤ C) :
    ‖∑ x ∈ s, ∑ y ∈ s, (starRingEnd ℂ) (u x) * K x y * v y‖ ^ 2
      ≤ C ^ 2 * (∑ x ∈ s, ‖u x‖ ^ 2) * (∑ y ∈ s, ‖v y‖ ^ 2) := by
  have hcol : ∀ y ∈ s, ∑ x ∈ s, ‖K x y‖ ≤ C := by
    intro y hy
    have : ∑ x ∈ s, ‖K x y‖ = ∑ x ∈ s, ‖K y x‖ :=
      sum_congr rfl fun x _ ↦ by rw [hK x y, Complex.norm_conj]
    rw [this]
    exact hrow y hy
  have := schur_bilinear s s K u v hrow hcol
  rwa [← sq] at this

end DosProofs
