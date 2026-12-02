import WTruncation.Cone
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Sqrt

/-!
# The `K`-points of the honeycomb lattice

The hypotheses of `WTruncation.Cone` hold for the honeycomb lattice with `2ω = ‖K - K'‖`, which
is the `ω` of the manuscript, `ω_j = ½ ‖K_j - K_j'‖`.

Let `b₁, b₂` be reciprocal basis vectors of equal length at an angle of 120 degrees,
`K = (2 b₁ + b₂)/3` and `K' = (b₁ + 2 b₂)/3` (coordinates `(2/3, 1/3)` and `(1/3, 2/3)` in the
basis, as in the addendum).

* `hexLattice b₁ b₂` is the reciprocal lattice `ℛ^*`.
* `hexK b₁ b₂ = (K + ℛ^*) ∪ (K' + ℛ^*)` is the set of all `K`-points.
* `hexK_add_mem`: it is invariant under the lattice.
* `hexK_sep`: two different `K`-points are at least `‖K - K'‖` apart.
-/

namespace WTruncation

open Complex

/-- The reciprocal lattice `ℛ^* = ℤ b₁ + ℤ b₂`. -/
def hexLattice (b₁ b₂ : ℂ) : AddSubgroup ℂ where
  carrier := {z | ∃ m n : ℤ, z = m * b₁ + n * b₂}
  add_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    exact ⟨m + m', n + n', by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨m, n, rfl⟩
    exact ⟨-m, -n, by push_cast; ring⟩

theorem mem_hexLattice {b₁ b₂ g : ℂ} :
    g ∈ hexLattice b₁ b₂ ↔ ∃ m n : ℤ, g = m * b₁ + n * b₂ :=
  Iff.rfl

/-- The set of all `K`-points, `(K + ℛ^*) ∪ (K' + ℛ^*)` with `K = (2 b₁ + b₂)/3` and
`K' = (b₁ + 2 b₂)/3`. -/
def hexK (b₁ b₂ : ℂ) : Set ℂ :=
  {z | ∃ g ∈ hexLattice b₁ b₂, z = (2 * b₁ + b₂) / 3 + g} ∪
    {z | ∃ g ∈ hexLattice b₁ b₂, z = (b₁ + 2 * b₂) / 3 + g}

theorem K_mem_hexK (b₁ b₂ : ℂ) : (2 * b₁ + b₂) / 3 ∈ hexK b₁ b₂ :=
  Or.inl ⟨0, (hexLattice b₁ b₂).zero_mem, by simp⟩

theorem K'_mem_hexK (b₁ b₂ : ℂ) : (b₁ + 2 * b₂) / 3 ∈ hexK b₁ b₂ :=
  Or.inr ⟨0, (hexLattice b₁ b₂).zero_mem, by simp⟩

/-- The set of all `K`-points is invariant under the reciprocal lattice. -/
theorem hexK_add_mem (b₁ b₂ : ℂ) :
    ∀ p ∈ hexK b₁ b₂, ∀ g ∈ hexLattice b₁ b₂, p + g ∈ hexK b₁ b₂ := by
  rintro p (⟨g₀, hg₀, rfl⟩ | ⟨g₀, hg₀, rfl⟩) g hg
  · exact Or.inl ⟨g₀ + g, (hexLattice b₁ b₂).add_mem hg₀ hg, by ring⟩
  · exact Or.inr ⟨g₀ + g, (hexLattice b₁ b₂).add_mem hg₀ hg, by ring⟩

/-- The difference of two `K`-points is `(A b₁ + B b₂)/3` with integers `A`, `B` such that
`3 ∣ A + B`. -/
theorem hexK_sub (b₁ b₂ a b : ℂ) (ha : a ∈ hexK b₁ b₂) (hb : b ∈ hexK b₁ b₂) :
    ∃ A B : ℤ, (3 : ℤ) ∣ A + B ∧ a - b = (A * b₁ + B * b₂) / 3 := by
  rcases ha with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩ <;> rcases hb with ⟨g', hg', rfl⟩ | ⟨g', hg', rfl⟩ <;>
    obtain ⟨m, n, rfl⟩ := mem_hexLattice.mp hg <;> obtain ⟨m', n', rfl⟩ := mem_hexLattice.mp hg'
  · exact ⟨3 * (m - m'), 3 * (n - n'), ⟨(m - m') + (n - n'), by ring⟩, by push_cast; ring⟩
  · exact ⟨3 * (m - m') + 1, 3 * (n - n') - 1, ⟨(m - m') + (n - n'), by ring⟩,
      by push_cast; ring⟩
  · exact ⟨3 * (m - m') - 1, 3 * (n - n') + 1, ⟨(m - m') + (n - n'), by ring⟩,
      by push_cast; ring⟩
  · exact ⟨3 * (m - m'), 3 * (n - n'), ⟨(m - m') + (n - n'), by ring⟩, by push_cast; ring⟩

/-- For integers `A`, `B`, not both zero, with `3 ∣ A + B`: `A² - AB + B² ≥ 3`. -/
theorem three_le_quadForm (A B : ℤ) (h3 : (3 : ℤ) ∣ A + B) (hne : A ≠ 0 ∨ B ≠ 0) :
    3 ≤ A ^ 2 - A * B + B ^ 2 := by
  obtain ⟨c, hc⟩ := h3
  have hA : A = 3 * c - B := by linarith
  have hdiv : A ^ 2 - A * B + B ^ 2 = 3 * (3 * c ^ 2 - 3 * c * B + B ^ 2) := by
    rw [hA]
    ring
  have hpos : 0 < A ^ 2 - A * B + B ^ 2 := by
    rcases hne with h | h
    · have hA2 : 0 < A ^ 2 := by positivity
      nlinarith [sq_nonneg (A - 2 * B)]
    · have hB2 : 0 < B ^ 2 := by positivity
      nlinarith [sq_nonneg (2 * A - B)]
  exact Int.le_of_dvd hpos ⟨_, hdiv⟩

section metric

variable (b₁ b₂ : ℂ) (hb : ‖b₁‖ = ‖b₂‖) (h12 : (b₁ * (starRingEnd ℂ) b₂).re = -‖b₁‖ ^ 2 / 2)

include hb h12

/-- The length of a real combination of the basis vectors:
`‖x b₁ + y b₂‖² = ‖b₁‖² (x² - xy + y²)`. -/
theorem sq_norm_comb (x y : ℝ) :
    ‖(x : ℂ) * b₁ + (y : ℂ) * b₂‖ ^ 2 = ‖b₁‖ ^ 2 * (x ^ 2 - x * y + y ^ 2) := by
  have hn1 : b₁.re * b₁.re + b₁.im * b₁.im = ‖b₁‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hn2 : b₂.re * b₂.re + b₂.im * b₂.im = ‖b₁‖ ^ 2 := by
    rw [hb, Complex.sq_norm, Complex.normSq_apply]
  have hc : b₁.re * b₂.re + b₁.im * b₂.im = -‖b₁‖ ^ 2 / 2 := by
    rw [← h12]
    simp [Complex.mul_re]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination x ^ 2 * hn1 + y ^ 2 * hn2 + 2 * x * y * hc

/-- `‖K - K'‖² = ‖b₁‖²/3`. -/
theorem sq_norm_K_sub_K' :
    ‖(2 * b₁ + b₂) / 3 - (b₁ + 2 * b₂) / 3‖ ^ 2 = ‖b₁‖ ^ 2 / 3 := by
  have e : (2 * b₁ + b₂) / 3 - (b₁ + 2 * b₂) / 3
      = ((1 / 3 : ℝ) : ℂ) * b₁ + ((-1 / 3 : ℝ) : ℂ) * b₂ := by
    push_cast
    ring
  rw [e, sq_norm_comb b₁ b₂ hb h12]
  ring

/-- **Separation of the `K`-points.** Two different `K`-points of a layer are at least
`‖K - K'‖ = 2ω` apart. -/
theorem hexK_sep :
    ∀ a ∈ hexK b₁ b₂, ∀ b ∈ hexK b₁ b₂, a ≠ b →
      2 * (‖(2 * b₁ + b₂) / 3 - (b₁ + 2 * b₂) / 3‖ / 2) ≤ dist a b := by
  intro a ha b hb' hab
  obtain ⟨A, B, h3, hAB⟩ := hexK_sub b₁ b₂ a b ha hb'
  have hne : A ≠ 0 ∨ B ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hab
    rw [← sub_eq_zero, hAB, hcon.1, hcon.2]
    simp
  have hq : (3 : ℝ) ≤ (A : ℝ) ^ 2 - A * B + (B : ℝ) ^ 2 := by
    exact_mod_cast three_le_quadForm A B h3 hne
  have e : a - b = ((A / 3 : ℝ) : ℂ) * b₁ + ((B / 3 : ℝ) : ℂ) * b₂ := by
    rw [hAB]
    push_cast
    ring
  have h1 : ‖a - b‖ ^ 2 = ‖b₁‖ ^ 2 * ((A / 3 : ℝ) ^ 2 - (A / 3) * (B / 3) + (B / 3 : ℝ) ^ 2) := by
    rw [e, sq_norm_comb b₁ b₂ hb h12]
  have h2 := sq_norm_K_sub_K' b₁ b₂ hb h12
  have hβ : 0 ≤ ‖b₁‖ ^ 2 := by positivity
  have h3' : ‖(2 * b₁ + b₂) / 3 - (b₁ + 2 * b₂) / 3‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
    rw [h1, h2]
    nlinarith [mul_le_mul_of_nonneg_left hq hβ]
  rw [dist_eq_norm]
  by_contra hcon
  push Not at hcon
  have h4 : ‖a - b‖ < ‖(2 * b₁ + b₂) / 3 - (b₁ + 2 * b₂) / 3‖ := by linarith
  have h5 := mul_self_lt_mul_self (norm_nonneg (a - b)) h4
  nlinarith

end metric

/-- **No second cone inside the window, honeycomb lattice.** Let `ω = ½ ‖K - K'‖`. For a label
`x = ((G_k, G_l), i)` with `‖ζ_x‖ < W ≤ ω`, every `K`-point of layer `i` other than
`c_x = (q + G_k + G_l) - ζ_x` is farther than `W` from the momentum `q + G_k + G_l`. -/
theorem no_second_cone_hex {ι : Type*} (b₁ b₂ : ℂ) (hb : ‖b₁‖ = ‖b₂‖)
    (h12 : (b₁ * (starRingEnd ℂ) b₂).re = -‖b₁‖ ^ 2 / 2) (θ : ι → ℝ) (q Kt : ℂ)
    (hKt : Kt ∈ hexK b₁ b₂) (i k l : ι) (Gk Gl : ℂ)
    (hGk : Gk ∈ layerSet θ (hexLattice b₁ b₂ : Set ℂ) k)
    (hGl : Gl ∈ layerSet θ (hexLattice b₁ b₂ : Set ℂ) l) (W : ℝ)
    (hW : W ≤ ‖(2 * b₁ + b₂) / 3 - (b₁ + 2 * b₂) / 3‖ / 2)
    (hx : ‖shifted θ q Kt i k l Gk Gl‖ < W) (c : ℂ) (hc : c ∈ layerSet θ (hexK b₁ b₂) i)
    (hne : c ≠ q + Gk + Gl - shifted θ q Kt i k l Gk Gl) :
    W < dist (q + Gk + Gl) c :=
  no_second_cone (hexLattice b₁ b₂) (hexK b₁ b₂) (hexK_add_mem b₁ b₂) θ q Kt hKt i k l Gk Gl
    hGk hGl _ W (hexK_sep b₁ b₂ hb h12) hW hx c hc hne

section manuscript

/-! The reciprocal basis of the manuscript, `B = (2π/3a) [[3, 0], [-√3, 2√3]]`, with
`c = 2π/(3a)`: the columns are `b₁ = c (3, -√3)` and `b₂ = c (0, 2√3)`. They satisfy the two
hypotheses of this file, and `(2 b₁ + b₂)/3`, `(b₁ + 2 b₂)/3` are the points
`K = (4π/3a) (1, 0)` and `K' = (2π/3a) (1, √3)` of the manuscript. -/

variable (c : ℝ)

/-- The two columns of `B` have the same length. -/
theorem manuscript_basis_norm :
    ‖(⟨3 * c, -(Real.sqrt 3 * c)⟩ : ℂ)‖ = ‖(⟨0, 2 * Real.sqrt 3 * c⟩ : ℂ)‖ := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h : ‖(⟨3 * c, -(Real.sqrt 3 * c)⟩ : ℂ)‖ ^ 2 = ‖(⟨0, 2 * Real.sqrt 3 * c⟩ : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only
    linear_combination (-3 * c ^ 2) * h3
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- The two columns of `B` are at an angle of 120 degrees. -/
theorem manuscript_basis_inner :
    ((⟨3 * c, -(Real.sqrt 3 * c)⟩ : ℂ) * (starRingEnd ℂ) (⟨0, 2 * Real.sqrt 3 * c⟩ : ℂ)).re
      = -‖(⟨3 * c, -(Real.sqrt 3 * c)⟩ : ℂ)‖ ^ 2 / 2 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  linear_combination (-3 * c ^ 2 / 2) * h3

/-- `(2 b₁ + b₂)/3 = K = 2c (1, 0)`. -/
theorem manuscript_K :
    (2 * (⟨3 * c, -(Real.sqrt 3 * c)⟩ : ℂ) + (⟨0, 2 * Real.sqrt 3 * c⟩ : ℂ)) / 3
      = (⟨2 * c, 0⟩ : ℂ) := by
  apply Complex.ext <;> simp <;> ring

/-- `(b₁ + 2 b₂)/3 = K' = c (1, √3)`. -/
theorem manuscript_K' :
    ((⟨3 * c, -(Real.sqrt 3 * c)⟩ : ℂ) + 2 * (⟨0, 2 * Real.sqrt 3 * c⟩ : ℂ)) / 3
      = (⟨c, Real.sqrt 3 * c⟩ : ℂ) := by
  apply Complex.ext
  · simp
  · simp
    ring

/-- For the basis of the manuscript, two different `K`-points of a layer are at least
`‖K - K'‖` apart, with `K = 2c (1, 0)` and `K' = c (1, √3)`. -/
theorem manuscript_hexK_sep :
    ∀ a ∈ hexK (⟨3 * c, -(Real.sqrt 3 * c)⟩ : ℂ) ⟨0, 2 * Real.sqrt 3 * c⟩,
      ∀ b ∈ hexK (⟨3 * c, -(Real.sqrt 3 * c)⟩ : ℂ) ⟨0, 2 * Real.sqrt 3 * c⟩, a ≠ b →
        2 * (‖(⟨2 * c, 0⟩ : ℂ) - ⟨c, Real.sqrt 3 * c⟩‖ / 2) ≤ dist a b := by
  have h := hexK_sep _ _ (manuscript_basis_norm c) (manuscript_basis_inner c)
  rwa [manuscript_K, manuscript_K'] at h

end manuscript

end WTruncation
