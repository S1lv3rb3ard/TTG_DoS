import WTruncation.Block
import WTruncation.Zone

/-!
# Step 8 and the statement of the lemma

* `weighted_sum_filter_le`: Step 8. A weighted sum of the full entries over the grid, minus the
  weighted sum of the truncated entries over the grid points with `χ = 1`, is bounded by the
  entry bound if the weights are nonnegative with sum at most `1`.
* `grid_weight_sum_le`: the weights `ν^* |Γ_j^*| / N²` of (2.48), (2.62)–(2.64) have sum at most
  `1` if every grid has at most `N²` points and `ν^* ∑_j |Γ_j^*| |𝒜_j| = 1`.
* `w_truncation_lemma`: the lemma of the addendum (Section 6), bound (bound), with the absolute
  constant `5`.
* `w_truncation_lemma_hex`: the same for the honeycomb lattice, where the two cases `χ = 1` and
  `χ = 0` are those of the manuscript, `q ∈ B_W(K_j) ∪ B_W(K_j')` or not, and (H1) is a condition
  on the spectra of the blocks of the intralayer part.
* `entryBound_eq_exp`: the bound in the form of (bound), with `exp(-2 ln((2+α)/2) ⌈N_W/2⌉)`.

In `w_truncation_lemma` the index `i` runs over the triples (layer `j`, sublattice, grid point
`q`); `x₀ i` is the zero label `(0, jα)`, `D i + V i` is `Ĥ_q^τ`, `w i = ν^* |Γ_j^*| / N²`, and
`Kt i` is the `K`-point of the unrotated layer for the window at this grid point.
-/

namespace WTruncation

open scoped InnerProductSpace

open Complex Metric

section Step8

variable {I : Type*}

theorem weighted_sum_le (S : Finset I) (w : I → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hsum : ∑ i ∈ S, w i ≤ 1) (a c : I → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ S, ‖a i - c i‖ ≤ B) :
    ‖∑ i ∈ S, (w i : ℂ) * a i - ∑ i ∈ S, (w i : ℂ) * c i‖ ≤ B := by
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ i ∈ S, ((w i : ℂ) * a i - (w i : ℂ) * c i)‖
      ≤ ∑ i ∈ S, ‖(w i : ℂ) * a i - (w i : ℂ) * c i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ S, w i * B := Finset.sum_le_sum fun i hi ↦ by
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
        exact mul_le_mul_of_nonneg_left (h i hi) (hw i hi)
    _ = (∑ i ∈ S, w i) * B := by rw [Finset.sum_mul]
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right hsum hB
    _ = B := one_mul B

/-- **Step 8.** `p i` says that the grid point of the index `i` has `χ = 1`. -/
theorem weighted_sum_filter_le (S : Finset I) (w : I → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hsum : ∑ i ∈ S, w i ≤ 1) (p : I → Prop) [DecidablePred p] (a c : I → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (h1 : ∀ i ∈ S, p i → ‖a i - c i‖ ≤ B) (h0 : ∀ i ∈ S, ¬p i → ‖a i‖ ≤ B) :
    ‖∑ i ∈ S, (w i : ℂ) * a i - ∑ i ∈ S with p i, (w i : ℂ) * c i‖ ≤ B := by
  rw [Finset.sum_filter]
  have e : ∑ i ∈ S, (if p i then (w i : ℂ) * c i else 0)
      = ∑ i ∈ S, (w i : ℂ) * (if p i then c i else 0) :=
    Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [e]
  refine weighted_sum_le S w hw hsum a _ hB fun i hi ↦ ?_
  by_cases hp : p i
  · simp only [hp, ↓reduceIte]
    exact h1 i hi hp
  · simp only [hp, ↓reduceIte, sub_zero]
    exact h0 i hi hp

/-- The weights of Step 8: for layers `j ∈ Js` with sublattices `As j`, grids `Ss j` of at most
`N²` points and `c j = ν^* |Γ_j^*|`, the weights `c j / N²` of the triples `(j, α, q)` have sum
at most `1` if `∑_j c j |𝒜_j| = 1`. -/
theorem grid_weight_sum_le {J A Q : Type*} (Js : Finset J) (As : J → Finset A)
    (Ss : J → Finset Q) (c : J → ℝ) (hc : ∀ j ∈ Js, 0 ≤ c j) {N : ℕ} (hN : N ≠ 0)
    (hS : ∀ j ∈ Js, (Ss j).card ≤ N ^ 2) (hnorm : ∑ j ∈ Js, c j * (As j).card = 1) :
    ∑ i ∈ Js.sigma (fun j ↦ As j ×ˢ Ss j), c i.1 / (N : ℝ) ^ 2 ≤ 1 := by
  rw [Finset.sum_sigma]
  calc ∑ j ∈ Js, ∑ _p ∈ As j ×ˢ Ss j, c j / (N : ℝ) ^ 2
      ≤ ∑ j ∈ Js, c j * (As j).card := Finset.sum_le_sum fun j hj ↦ by
        have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
        have h1 : ((Ss j).card : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hS j hj
        have h2 : ((Ss j).card : ℝ) / (N : ℝ) ^ 2 ≤ 1 := (div_le_one hN2).mpr h1
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
        push_cast
        calc ((As j).card : ℝ) * (Ss j).card * (c j / (N : ℝ) ^ 2)
            = c j * (As j).card * ((Ss j).card / (N : ℝ) ^ 2) := by ring
          _ ≤ c j * (As j).card * 1 :=
              mul_le_mul_of_nonneg_left h2 (mul_nonneg (hc j hj) (Nat.cast_nonneg _))
          _ = c j * (As j).card := mul_one _
    _ = 1 := hnorm

end Step8

/-- The bound in the form of (bound): `(2/(2+α))^(2⌈N/2⌉) = exp(-2 ln((2+α)/2) ⌈N/2⌉)`. -/
theorem entryBound_eq_exp {α : ℝ} (hα : 0 < α) (h ε : ℝ) (N : ℕ) :
    entryBound α h ε N
      = 5 * (1 / ε * Real.exp (-(α ^ 2 * h ^ 2) / (8 * ε ^ 2))
        + h ^ 2 / ε ^ 3 * Real.exp (-2 * Real.log ((2 + α) / 2) * ⌈(N : ℝ) / 2⌉₊)) := by
  unfold entryBound
  rw [ceil_half, decay_eq_exp α hα]

section Lemma

variable {ι Ω : Type*} [Fintype ι] {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
  [CompleteSpace ℋ] {b : HilbertBasis Ω ℂ ℋ} {θ : ι → ℝ} {lay : Ω → ι} {G : Ω → ι → ℂ}
  {Λ : AddSubgroup ℂ} {K0 : Set ℂ} {τ ω W₀ W s E h ε α : ℝ} {I : Type*}

/-- **The W-truncation lemma (addendum, Section 6, bound (bound)).**

Data: a finite set `S` of indices `i` (layer, sublattice, grid point) with weights `w i ≥ 0`,
`∑ w i ≤ 1`; for each `i` the base momentum `q i`, the operator `D i + V i` (`Ĥ_q^τ`), the zero
label `x₀ i` and the point `Kt i` that fixes the centres `K̃_t = Rot(θ_t) Kt i` of the window.

Hypotheses: `IsLayerOperator` (structure of (2.53)–(2.54), `‖V i‖ ≤ h`); `0 < ε ≤ h`, `α > 0`;
two different `K`-points are at least `2ω` apart and `0 < W ≤ ω`; (H1) in block form, with
`η = (2 + α) h`: for every site `(l, g)` at Dirac distance at least `W₀`, the block of `D i` at
this site satisfies `‖(E - D i) φ‖ ≥ η ‖φ‖`; and `hχ`: each zero label lies in the window or has
Dirac distance at least `W`.

Conclusion: the weighted sum of the entries of `δ_ε(E - Ĥ_q^τ)` at the zero labels and the
weighted sum, over the indices whose zero label lies in the window, of the entries of
`δ_ε(E - P_W Ĥ_q^τ P_W)` differ by at most
`5 (ε⁻¹ exp(-α² h² / (8 ε²)) + h² ε⁻³ (2/(2+α))^(2 ⌈N_W/2⌉))`,
`N_W = ⌊(W - W₀) / (s (τ + W))⌋`. -/
theorem w_truncation_lemma (S : Finset I) (w : I → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hsum : ∑ i ∈ S, w i ≤ 1) (D V : I → ℋ →L[ℂ] ℋ) (q Kt : I → ℂ) (x₀ : I → Ω)
    (hH : ∀ i ∈ S, IsLayerOperator b (D i) (V i) θ (q i) lay G Λ K0 τ s h)
    (hKt : ∀ i ∈ S, Kt i ∈ K0)
    (hsep : ∀ a ∈ K0, ∀ c ∈ K0, a ≠ c → 2 * ω ≤ dist a c)
    (hh : 0 < h) (hε : 0 < ε) (hεh : ε ≤ h) (hα : 0 < α) (hs : 0 < s) (hτ : 0 ≤ τ)
    (hW : 0 < W) (hWω : W ≤ ω)
    (hH1 : ∀ i ∈ S, ∀ (l : ι) (g : ι → ℂ),
      W₀ ≤ infDist (q i + ∑ t, g t) (layerSet θ K0 l) →
        ∀ φ : ℋ, proj b {x | lay x = l ∧ G x = g} φ = φ →
          (2 + α) * h * ‖φ‖ ≤ ‖(E : ℂ) • φ - D i φ‖)
    (hχ : ∀ i ∈ S, ‖zeta θ (q i) (Kt i) lay G (x₀ i)‖ < W ∨
      W ≤ dirac θ (q i) lay G K0 (x₀ i)) :
    ‖∑ i ∈ S, (w i : ℂ) * ⟪b (x₀ i), cfc (gaussC ε E) (D i + V i) (b (x₀ i))⟫_ℂ
        - ∑ i ∈ S with ‖zeta θ (q i) (Kt i) lay G (x₀ i)‖ < W,
            (w i : ℂ) * ⟪b (x₀ i), cfc (gaussC ε E)
              (proj b {x | ‖zeta θ (q i) (Kt i) lay G x‖ < W} * (D i + V i)
                * proj b {x | ‖zeta θ (q i) (Kt i) lay G x‖ < W}) (b (x₀ i))⟫_ℂ‖
      ≤ entryBound α h ε (ringCount W₀ W (s * (τ + W))) := by
  have hb : ∀ i ∈ S, _ := fun i hi ↦
    entry_bound (hH i hi) (hKt i hi) hsep hh hε hεh hα hs hτ hW hWω
      (gap_of_site_blocks (hH i hi) (by positivity) (hH1 i hi)) (x₀ i)
  exact weighted_sum_filter_le S w hw hsum _ _ _ (entryBound_nonneg hα hε _)
    (fun i hi hp ↦ (hb i hi).1 hp) (fun i hi hp ↦ (hb i hi).2 ((hχ i hi).resolve_left hp))

/-- **The lemma for the honeycomb lattice.** `b₁, b₂` are reciprocal basis vectors of equal
length at an angle of 120 degrees, `K = (2 b₁ + b₂)/3`, `K' = (b₁ + 2 b₂)/3`,
`ω = ½ ‖K - K'‖`. For each index `i`, `x₀ i` is a zero label (`G (x₀ i) = 0`) of the layer
`j = lay (x₀ i)`, the base momentum `q i = Rot(θ_j) (c₁ b₁ + c₂ b₂)`, `0 ≤ c₁, c₂ < 1`, lies in
the Brillouin zone `Γ_j^*`, and `Kt i ∈ {K, K'}` is such that `Rot(θ_j) Kt i` is the point of
`{K_j, K_j'}` closest to `q i`. Then `‖ζ_{x₀}‖ < W` says `q i ∈ B_W(K_j) ∪ B_W(K_j')`, and the
hypothesis `hχ` of `w_truncation_lemma` holds by equation (chi).

(H1): `U l g` is the finite set of labels of the site `(l, g)` (the labels `(G, lα)`,
`α ∈ 𝒜_l`), and `blockMatrix b (D i) (U l g)` is the block of the intralayer part at this site,
whose spectrum is `σ_l(p)`, `p = q i + ∑ t, g t`. For every site at Dirac distance at least `W₀`
the spectrum of the block has distance at least `η = (2 + α) h` from `E`. -/
theorem w_truncation_lemma_hex [DecidableEq Ω] (b₁ b₂ : ℂ) (hb : ‖b₁‖ = ‖b₂‖)
    (h12 : (b₁ * (starRingEnd ℂ) b₂).re = -‖b₁‖ ^ 2 / 2)
    (S : Finset I) (w : I → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hsum : ∑ i ∈ S, w i ≤ 1) (D V : I → ℋ →L[ℂ] ℋ) (q Kt : I → ℂ) (x₀ : I → Ω)
    (c₁ c₂ : I → ℝ)
    (hH : ∀ i ∈ S, IsLayerOperator b (D i) (V i) θ (q i) lay G (hexLattice b₁ b₂)
      (hexK b₁ b₂) τ s h)
    (hx₀ : ∀ i ∈ S, ∀ t, G (x₀ i) t = 0)
    (hq : ∀ i ∈ S, q i = rot (θ (lay (x₀ i))) ((c₁ i : ℂ) * b₁ + (c₂ i : ℂ) * b₂))
    (hc₁ : ∀ i ∈ S, 0 ≤ c₁ i ∧ c₁ i < 1) (hc₂ : ∀ i ∈ S, 0 ≤ c₂ i ∧ c₂ i < 1)
    (hKt : ∀ i ∈ S, Kt i = (2 * b₁ + b₂) / 3 ∨ Kt i = (b₁ + 2 * b₂) / 3)
    (hmin : ∀ i ∈ S,
      ‖q i - rot (θ (lay (x₀ i))) (Kt i)‖ ≤ ‖q i - rot (θ (lay (x₀ i))) ((2 * b₁ + b₂) / 3)‖ ∧
      ‖q i - rot (θ (lay (x₀ i))) (Kt i)‖ ≤ ‖q i - rot (θ (lay (x₀ i))) ((b₁ + 2 * b₂) / 3)‖)
    (hh : 0 < h) (hε : 0 < ε) (hεh : ε ≤ h) (hα : 0 < α) (hs : 0 < s) (hτ : 0 ≤ τ)
    (hW : 0 < W) (hWω : W ≤ ‖(2 * b₁ + b₂) / 3 - (b₁ + 2 * b₂) / 3‖ / 2)
    (U : ι → (ι → ℂ) → Finset Ω) (hU : ∀ l g x, x ∈ U l g ↔ lay x = l ∧ G x = g)
    (hH1 : ∀ i ∈ S, ∀ (l : ι) (g : ι → ℂ),
      W₀ ≤ infDist (q i + ∑ t, g t) (layerSet θ (hexK b₁ b₂) l) →
        ∀ t ∈ spectrum ℂ (blockMatrix b (D i) (U l g)), (2 + α) * h ≤ ‖(E : ℂ) - t‖) :
    ‖∑ i ∈ S, (w i : ℂ) * ⟪b (x₀ i), cfc (gaussC ε E) (D i + V i) (b (x₀ i))⟫_ℂ
        - ∑ i ∈ S with ‖q i - rot (θ (lay (x₀ i))) (Kt i)‖ < W,
            (w i : ℂ) * ⟪b (x₀ i), cfc (gaussC ε E)
              (proj b {x | ‖zeta θ (q i) (Kt i) lay G x‖ < W} * (D i + V i)
                * proj b {x | ‖zeta θ (q i) (Kt i) lay G x‖ < W}) (b (x₀ i))⟫_ℂ‖
      ≤ entryBound α h ε (ringCount W₀ W (s * (τ + W))) := by
  have hz : ∀ i ∈ S, zeta θ (q i) (Kt i) lay G (x₀ i) = q i - rot (θ (lay (x₀ i))) (Kt i) :=
    fun i hi ↦ by simp [zeta, hx₀ i hi, rot_zero]
  have hmain := w_truncation_lemma (b := b) (E := E) (W₀ := W₀) S w hw hsum D V q Kt x₀ hH
    (fun i hi ↦ by
      rcases hKt i hi with h1 | h1
      · rw [h1]
        exact K_mem_hexK b₁ b₂
      · rw [h1]
        exact K'_mem_hexK b₁ b₂)
    (hexK_sep b₁ b₂ hb h12) hh hε hεh hα hs hτ hW hWω
    (fun i hi ↦ site_blocks_of_spectrum (hH i hi) (by positivity) U hU (hH1 i hi))
    (fun i hi ↦ zero_label_dichotomy b₁ b₂ hb h12 θ lay G (x₀ i) (hx₀ i hi) (q i) (Kt i)
      (hq i hi) (hc₁ i hi).1 (hc₁ i hi).2 (hc₂ i hi).1 (hc₂ i hi).2 hWω (hmin i hi))
  have hfilter : (S.filter fun i ↦ ‖q i - rot (θ (lay (x₀ i))) (Kt i)‖ < W)
      = S.filter fun i ↦ ‖zeta θ (q i) (Kt i) lay G (x₀ i)‖ < W :=
    Finset.filter_congr fun i hi ↦ by rw [hz i hi]
  rw [hfilter]
  exact hmain

end Lemma

end WTruncation
