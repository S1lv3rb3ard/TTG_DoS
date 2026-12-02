import WTruncation.Hop

/-!
# Step 1(c): no second cone inside the window

Let `K0` be the set of all `K`-points of the unrotated layer and `Λ` its reciprocal lattice.
The hypotheses are:

* `hK`: `K0` is invariant under the translations of `Λ`;
* `hsep`: two different points of `K0` are at least `2ω` apart;
* `hKt`: `Kt ∈ K0`.

For the honeycomb lattice they are proved in `WTruncation.Hexagonal` with
`2ω = ‖K - K'‖`.

Main results, for a label `x = ((G_k, G_l), i)` with momentum `p = q + G_k + G_l` and shifted
momentum `ζ_x`:

* `center_mem`: `c_x = p - ζ_x` is a `K`-point of layer `i`;
* `diracDist_le_norm_shifted`: the Dirac distance of `x` is at most `‖ζ_x‖`;
* `two_omega_sub_le_dist`: every other `K`-point of layer `i` is at distance at least
  `2ω - ‖ζ_x‖` from `p`;
* `no_second_cone`: if `‖ζ_x‖ < W` and `W ≤ ω` (a label of the window), every other `K`-point
  of layer `i` is farther than `W` from `p`;
* `diracDist_eq_norm_shifted`: if `‖ζ_x‖ ≤ ω`, the Dirac distance of `x` equals `‖ζ_x‖`.

No other condition on `W` is used.
-/

namespace WTruncation

open Complex Metric

variable {ι : Type*} (Λ : AddSubgroup ℂ) (K0 : Set ℂ)

/-- The image of a `Λ`-invariant set under a rotation is invariant under the rotated lattice;
stated for the points that occur in the shifted momentum. -/
theorem center_mem (hK : ∀ p ∈ K0, ∀ g ∈ Λ, p + g ∈ K0) (θ : ι → ℝ) (q Kt : ℂ) (hKt : Kt ∈ K0)
    (i k l : ι) (Gk Gl : ℂ) (hGk : Gk ∈ layerSet θ (Λ : Set ℂ) k)
    (hGl : Gl ∈ layerSet θ (Λ : Set ℂ) l) :
    q + Gk + Gl - shifted θ q Kt i k l Gk Gl ∈ layerSet θ K0 i := by
  obtain ⟨gk, hgk, rfl⟩ := hGk
  obtain ⟨gl, hgl, rfl⟩ := hGl
  rw [momentum_sub_shifted]
  refine ⟨Kt + gk + gl, hK _ (hK _ hKt _ hgk) _ hgl, ?_⟩
  have e1 : rot (θ i - θ k) (rot (θ k) gk) = rot (θ i) gk := by
    rw [rot_rot, sub_add_cancel]
  have e2 : rot (θ i - θ l) (rot (θ l) gl) = rot (θ i) gl := by
    rw [rot_rot, sub_add_cancel]
  rw [e1, e2, rot_add, rot_add]

section window

variable (hK : ∀ p ∈ K0, ∀ g ∈ Λ, p + g ∈ K0) (θ : ι → ℝ) (q Kt : ℂ) (hKt : Kt ∈ K0)
  (i k l : ι) (Gk Gl : ℂ) (hGk : Gk ∈ layerSet θ (Λ : Set ℂ) k)
  (hGl : Gl ∈ layerSet θ (Λ : Set ℂ) l)

include hK hKt hGk hGl

/-- Step 1(c): the Dirac distance of a label is at most the length of its shifted momentum. -/
theorem diracDist_le_norm_shifted :
    infDist (q + Gk + Gl) (layerSet θ K0 i) ≤ ‖shifted θ q Kt i k l Gk Gl‖ := by
  have hc := center_mem Λ K0 hK θ q Kt hKt i k l Gk Gl hGk hGl
  have h := infDist_le_dist_of_mem (x := q + Gk + Gl) hc
  rwa [dist_eq_norm, sub_sub_cancel] at h

/-- Step 1(c): every `K`-point of layer `i` other than `c_x = p - ζ_x` is at distance at least
`2ω - ‖ζ_x‖` from the momentum `p = q + G_k + G_l` of the label. -/
theorem two_omega_sub_le_dist (ω : ℝ) (hsep : ∀ a ∈ K0, ∀ b ∈ K0, a ≠ b → 2 * ω ≤ dist a b)
    (c : ℂ) (hc : c ∈ layerSet θ K0 i) (hne : c ≠ q + Gk + Gl - shifted θ q Kt i k l Gk Gl) :
    2 * ω - ‖shifted θ q Kt i k l Gk Gl‖ ≤ dist (q + Gk + Gl) c := by
  have hcx := center_mem Λ K0 hK θ q Kt hKt i k l Gk Gl hGk hGl
  obtain ⟨a, ha, rfl⟩ := hc
  obtain ⟨b, hb, hbx⟩ := hcx
  have hab : a ≠ b := by
    rintro rfl
    exact hne hbx
  have h1 : 2 * ω ≤ dist (rot (θ i) a) (rot (θ i) b) := by
    rw [(isometry_rot (θ i)).dist_eq]
    exact hsep a ha b hb hab
  have h2 : dist (q + Gk + Gl) (rot (θ i) b) = ‖shifted θ q Kt i k l Gk Gl‖ := by
    rw [hbx, dist_eq_norm, sub_sub_cancel]
  have h3 := dist_triangle (rot (θ i) a) (q + Gk + Gl) (rot (θ i) b)
  rw [dist_comm (rot (θ i) a) (q + Gk + Gl)] at h3
  linarith

/-- **No second cone inside the window.** If `‖ζ_x‖ < W` and `W ≤ ω`, then every `K`-point of
layer `i` other than `c_x` is farther than `W` from the momentum of the label `x`. -/
theorem no_second_cone (ω W : ℝ) (hsep : ∀ a ∈ K0, ∀ b ∈ K0, a ≠ b → 2 * ω ≤ dist a b)
    (hW : W ≤ ω) (hx : ‖shifted θ q Kt i k l Gk Gl‖ < W)
    (c : ℂ) (hc : c ∈ layerSet θ K0 i) (hne : c ≠ q + Gk + Gl - shifted θ q Kt i k l Gk Gl) :
    W < dist (q + Gk + Gl) c := by
  have h := two_omega_sub_le_dist Λ K0 hK θ q Kt hKt i k l Gk Gl hGk hGl ω hsep c hc hne
  linarith

/-- Step 1(c) and Step 2(i): if `‖ζ_x‖ ≤ ω`, the Dirac distance of the label `x` equals
`‖ζ_x‖`. -/
theorem diracDist_eq_norm_shifted (ω : ℝ)
    (hsep : ∀ a ∈ K0, ∀ b ∈ K0, a ≠ b → 2 * ω ≤ dist a b)
    (hx : ‖shifted θ q Kt i k l Gk Gl‖ ≤ ω) :
    infDist (q + Gk + Gl) (layerSet θ K0 i) = ‖shifted θ q Kt i k l Gk Gl‖ := by
  have hcx := center_mem Λ K0 hK θ q Kt hKt i k l Gk Gl hGk hGl
  refine le_antisymm (diracDist_le_norm_shifted Λ K0 hK θ q Kt hKt i k l Gk Gl hGk hGl) ?_
  rw [le_infDist ⟨_, hcx⟩]
  intro c hc
  by_cases hne : c = q + Gk + Gl - shifted θ q Kt i k l Gk Gl
  · rw [hne, dist_eq_norm, sub_sub_cancel]
  · have h := two_omega_sub_le_dist Λ K0 hK θ q Kt hKt i k l Gk Gl hGk hGl ω hsep c hc hne
    linarith

end window

end WTruncation
