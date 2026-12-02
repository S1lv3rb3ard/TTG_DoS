/-
Elementary steps of the corrections of 1 December 2026 to the manuscript.
Lean 4.35.0, Mathlib v4.35.0.

These are the arithmetic and triangle-inequality steps of the new statements. The statements
themselves (Proposition 2.3 on the moiré-cell rule, the covariance lemma, the proof of the trace
formula, the lattice-tail lemma) are NOT formalized here.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.Floor.Ring

namespace DraftChecks

/-! ### Proposition on the moiré-cell rule, part (ii): the cell lies in the disk -/

/-- For `y ∈ [0,1)²` the hexagonal form is at most `max(y₁,y₂)²`. With
`‖(B_k - B_j) y‖² = 3 ‖K_j - K_k‖² (y₁² - y₁ y₂ + y₂²)` this is the bound in the proof of (ii). -/
theorem hex_form_le_max_sq (y₁ y₂ : ℝ) (h₁ : 0 ≤ y₁) (h₂ : 0 ≤ y₂) :
    y₁ ^ 2 - y₁ * y₂ + y₂ ^ 2 ≤ (max y₁ y₂) ^ 2 := by
  rcases le_total y₁ y₂ with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

theorem hex_form_lt_one (y₁ y₂ : ℝ) (h₁ : 0 ≤ y₁) (h₂ : 0 ≤ y₂) (h₁' : y₁ < 1) (h₂' : y₂ < 1) :
    y₁ ^ 2 - y₁ * y₂ + y₂ ^ 2 < 1 := by
  have h := hex_form_le_max_sq y₁ y₂ h₁ h₂
  have hm : max y₁ y₂ < 1 := max_lt h₁' h₂'
  have hm0 : 0 ≤ max y₁ y₂ := le_max_of_le_left h₁
  nlinarith

/-- Two vectors of equal length `c` whose sum has the same length have inner product `-c²/2`;
written with the squared lengths: if `a² = b² = c2` and `a² + 2 p + b² = c2` then `p = -c2/2`. -/
theorem inner_of_equal_lengths (c2 p : ℝ) (h : c2 + 2 * p + c2 = c2) : p = -c2 / 2 := by
  linarith

/-- With inner product `-c2/2`, the squared length of `y₁ a + y₂ b` is `c2 (y₁² - y₁ y₂ + y₂²)`. -/
theorem sq_length_cell (c2 y₁ y₂ : ℝ) :
    y₁ ^ 2 * c2 + 2 * (y₁ * y₂) * (-c2 / 2) + y₂ ^ 2 * c2 = c2 * (y₁ ^ 2 - y₁ * y₂ + y₂ ^ 2) := by
  ring

/-! ### Part (i): the shifted momenta of the three layers move by the same vector -/

section shifted
variable {M : Type*} [AddCommGroup M]

/-- Layer `l` (the third layer): the components change by `-B_j n` and `B_k n`; the shifted
momentum `∑_{t≠l} (B_t - B_l) B_t⁻¹ g_t` is `-(B_j n - B_l n) + (B_k n - B_l n) = B_k n - B_j n`. -/
theorem shifted_third_layer (bj bk bl : M) : -(bj - bl) + (bk - bl) = bk - bj := by abel

/-- Layer `k`: only the component in `R_j^*` changes, by `-B_j n`, and
`(B_j - B_k) B_j⁻¹ (-B_j n) = -(B_j n - B_k n)`. -/
theorem shifted_layer_k (bj bk : M) : -(bj - bk) = bk - bj := by abel

/-- The sum of the three translations is `G = (B_k - B_j) n`. -/
theorem translation_sum (bj bk : M) : -bj + bk + 0 = bk - bj := by abel

end shifted

/-! ### Triangle-inequality steps -/

section norms
variable {E : Type*} [NormedAddCommGroup E]

/-- Valley condition (supplement, after the connectedness corollary): if `q` is within `W` of
`K_t` and `W + ‖K_j - K_t‖ < ½ ‖K_j - K_j'‖`, then `K_j` is strictly closer to `q` than `K_j'`. -/
theorem nearest_valley (q Kt Kj Kj' : E) (W : ℝ) (hq : ‖q - Kt‖ < W)
    (hW : W + ‖Kj - Kt‖ < (1 / 2) * ‖Kj - Kj'‖) : ‖q - Kj‖ < ‖q - Kj'‖ := by
  have h1 : ‖q - Kj‖ ≤ ‖q - Kt‖ + ‖Kt - Kj‖ := by
    have := norm_add_le (q - Kt) (Kt - Kj)
    simpa using this
  have h2 : ‖Kt - Kj‖ = ‖Kj - Kt‖ := norm_sub_rev Kt Kj
  have h3 : ‖Kj - Kj'‖ ≤ ‖q - Kj‖ + ‖q - Kj'‖ := by
    have := norm_sub_le (q - Kj') (q - Kj)
    have e : q - Kj' - (q - Kj) = Kj - Kj' := by abel
    rw [e] at this
    linarith
  linarith

/-- The terms of the moiré-cell rule: if `‖p‖ < c` (a point of the cell) and `‖p + G‖ < W`
(the mask), then `‖G‖ < W + c`. -/
theorem moire_shift_bound (p G : E) (W c : ℝ) (hp : ‖p‖ < c) (hG : ‖p + G‖ < W) :
    ‖G‖ < W + c := by
  have h : ‖G‖ ≤ ‖p + G‖ + ‖p‖ := by
    have := norm_sub_le (p + G) p
    have e : p + G - p = G := by abel
    rw [e] at this
    exact this
  linarith

/-- Part (iii): a component shorter than `L - ℓ` stays shorter than `L` after a translation of
length `ℓ`. -/
theorem component_inner (x g : E) (L ℓ : ℝ) (hg : ‖g‖ = ℓ) (hx : ‖x‖ < L - ℓ) : ‖x + g‖ < L := by
  have := norm_add_le x g
  linarith

/-- Part (iii): if the translated component is shorter than `L`, the component is shorter than
`L + ℓ`. -/
theorem component_outer (x g : E) (L ℓ : ℝ) (hg : ‖g‖ = ℓ) (hx : ‖x + g‖ < L) : ‖x‖ < L + ℓ := by
  have h : ‖x‖ ≤ ‖x + g‖ + ‖g‖ := by
    have := norm_sub_le (x + g) g
    have e : x + g - g = x := by abel
    rw [e] at this
    exact this
  linarith

/-- Lattice-tail lemma: for `y` in the cell `ξ + G + Γ` of diameter `d` containing its corner,
`‖ξ + G‖ ≥ ‖y‖ - d` and `‖y‖ ≥ ‖ξ + G‖ - d`. -/
theorem cell_point (y c : E) (d : ℝ) (h : ‖y - c‖ ≤ d) : ‖y‖ - d ≤ ‖c‖ ∧ ‖c‖ - d ≤ ‖y‖ := by
  constructor
  · have := norm_sub_le y (y - c)
    have e : y - (y - c) = c := by abel
    have h' : ‖y‖ ≤ ‖c‖ + ‖y - c‖ := by
      have := norm_add_le c (y - c)
      have e' : c + (y - c) = y := by abel
      rw [e'] at this
      exact this
    linarith
  · have h' : ‖c‖ ≤ ‖y‖ + ‖y - c‖ := by
      have := norm_sub_le y (y - c)
      have e : y - (y - c) = c := by abel
      rw [e] at this
      exact this
    linarith

end norms

/-! ### Constants and weights -/

/-- `ν* = (∑_j |A_j| |Γ_j^*|)⁻¹ = (6 |Γ^*|)⁻¹` for three layers with two orbitals and equal cell
areas `g`. -/
theorem nu_star (g : ℝ) : (2 * g + 2 * g + 2 * g)⁻¹ = (6 * g)⁻¹ := by
  congr 1; ring

/-- The weight `ν* |Γ_j^*| = 1/6` of each orbital in `T`, which is the factor `(1/3)(1/|A_j|)` of
the momentum LDoS. -/
theorem weight_one_sixth (g : ℝ) (hg : 0 < g) :
    (6 * g)⁻¹ * g = 1 / 6 ∧ (1 / 3 : ℝ) * (1 / 2) = 1 / 6 := by
  constructor
  · field_simp
  · norm_num

/-- The weights of `T_N` sum to one: `N²` nodes for each of the six orbitals, each with the
weight `ν* |Γ^*| / N²`. -/
theorem weights_sum (g N : ℝ) (hg : 0 < g) (hN : 0 < N) :
    6 * N ^ 2 * ((6 * g)⁻¹ * g / N ^ 2) = 1 := by
  field_simp

/-- L-truncation lemma: for `γ L ≥ 1`, `(1 + γ L)/γ² ≤ 2 L/γ`. -/
theorem L_factor (γ L : ℝ) (hγ : 0 < γ) (h : 1 ≤ γ * L) : (1 + γ * L) / γ ^ 2 ≤ 2 * L / γ := by
  rw [div_le_div_iff₀ (by positivity) hγ]
  nlinarith [mul_pos hγ hγ]

/-- L-truncation lemma: a perturbation of norm at most `ε/2` and a resolvent of norm at most
`1/ε` have product at most `1/2`. -/
theorem neumann_half (ε r δ : ℝ) (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hr : r ≤ 1 / ε)
    (hδ : δ ≤ ε / 2) : r * δ ≤ 1 / 2 := by
  have h1 : r * δ ≤ (1 / ε) * (ε / 2) := mul_le_mul hr hδ hδ0 (by positivity)
  have h2 : (1 / ε) * (ε / 2) = 1 / 2 := by field_simp
  linarith

/-- Tail integral of the lattice-tail lemma, as the antiderivative identity
`-(ρ/γ + 1/γ²)' + γ (ρ/γ + 1/γ²) = ρ`, that is, `d/dρ [-e^{-γρ}(ρ/γ + 1/γ²)] = ρ e^{-γρ}`
after division by `e^{-γρ}`. -/
theorem tail_antiderivative (γ ρ : ℝ) (hγ : 0 < γ) : -(1 / γ) + γ * (ρ / γ + 1 / γ ^ 2) = ρ := by
  field_simp
  ring

/-- Chebyshev order: with `P s ε = 4`, `P² s³ ε³ = 16 s ε`. -/
theorem cheb_order (P s ε : ℝ) (h : P * s * ε = 4) : P ^ 2 * s ^ 3 * ε ^ 3 = 16 * (s * ε) := by
  have : P ^ 2 * s ^ 3 * ε ^ 3 = (P * s * ε) ^ 2 * (s * ε) := by ring
  rw [this, h]; norm_num

/-! ### Section 3: the hypothesis (H1) and the number of rings -/

/-- With `‖H_inter‖ ≥ 0.512 eV`, the threshold `0.2 + 2 ‖H_inter‖` exceeds the band value
`1.201 eV` found at distance `0.30` from the K-points, so `W₀ > 0.30`. -/
theorem H1_threshold (h : ℝ) (hh : 0.512 ≤ h) : (1.201 : ℝ) < 0.2 + 2 * h := by linarith

/-- (H1) can hold below the M-point value `1.611 eV` only if `‖H_inter‖ < 0.706 eV`. -/
theorem H1_cap (h : ℝ) (hh : 0.2 + 2 * h ≤ 1.611) : h < 0.706 := by linarith

/-- The number of rings is zero when `W₀ < W < W₀ + d`, where `d` is the denominator of `N_W`. -/
theorem NW_zero (W W₀ d : ℝ) (hd : 0 < d) (h0 : W₀ < W) (h1 : W < W₀ + d) :
    ⌊(W - W₀) / d⌋ = 0 := by
  rw [Int.floor_eq_zero_iff]
  constructor
  · apply div_nonneg <;> linarith
  · rw [div_lt_one hd]; linarith

/-- For the triple `[-1.4, 0, 2.8]` (denominator `0.415`) and `W ≤ 0.45`, with `W₀ > 0.30`. -/
theorem NW_zero_set1 (W W₀ : ℝ) (hW0 : 0.30 < W₀) (hW : W ≤ 0.45) (h0 : W₀ < W) :
    ⌊(W - W₀) / 0.415⌋ = 0 :=
  NW_zero W W₀ 0.415 (by norm_num) h0 (by linarith)

end DraftChecks

#print axioms DraftChecks.hex_form_lt_one
#print axioms DraftChecks.nearest_valley
#print axioms DraftChecks.moire_shift_bound
#print axioms DraftChecks.component_inner
#print axioms DraftChecks.component_outer
#print axioms DraftChecks.cell_point
#print axioms DraftChecks.L_factor
#print axioms DraftChecks.NW_zero_set1
#print axioms DraftChecks.weights_sum
