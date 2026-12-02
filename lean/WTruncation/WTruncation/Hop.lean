import WTruncation.Rotation

/-!
# Step 1 of the proof: one interlayer entry

Notation of the addendum (Section 6) and of the manuscript, (2.53)–(2.58).

* `θ : ι → ℝ` are the twist angles of the layers, `ι` the set of layers.
* `layerSet θ S i = Rot(θ_i) S`. With the reciprocal lattice `Λ` of the unrotated layer,
  `layerSet θ Λ i` is `ℛ_i^*`; with the set `K0` of all `K`-points of the unrotated layer,
  `layerSet θ K0 i` is `𝒦_i`.
* `shifted θ q Kt i k l Gk Gl` is the shifted momentum `ζ_x` of the label `x = ((G_k, G_l), i)`:
  the vector whose length is compared with `W` in (2.58). Here `K̃_i = Rot(θ_i) Kt`
  (same valley in all layers), and `(B_k - B_i) B_k⁻¹ G_k = G_k - Rot(θ_i - θ_k) G_k`
  (`layerBasis_change`).

A nonzero interlayer entry joins `x = ((G_k, G_l), i)` and `y = ((G_i', G_l), k)`, and
`ξ = q + G_i' + G_k + G_l` has `‖ξ‖ < τ` (2.54).

Main results:
* `hop_center`, `hop_identity`, `norm_hop`, `norm_shifted_hop_le`: Step 1(b), equation (hop).
* `abs_diracDist_sub_le`: Step 1(a), equation (hopd).
-/

namespace WTruncation

open Complex Metric

variable {ι : Type*}

/-- `Rot(θ_i) S`: the copy of the set `S` of the unrotated layer that belongs to layer `i`. -/
def layerSet (θ : ι → ℝ) (S : Set ℂ) (i : ι) : Set ℂ := rot (θ i) '' S

/-- The shifted momentum `ζ_x = q - K̃_i + (B_k - B_i) B_k⁻¹ G_k + (B_l - B_i) B_l⁻¹ G_l` of the
label `x = ((G_k, G_l), i)`, see (2.58), with `K̃_i = Rot(θ_i) Kt` and
`(B_k - B_i) B_k⁻¹ = I - Rot(θ_i - θ_k)`. -/
noncomputable def shifted (θ : ι → ℝ) (q Kt : ℂ) (i k l : ι) (Gk Gl : ℂ) : ℂ :=
  q - rot (θ i) Kt + (Gk - rot (θ i - θ k) Gk) + (Gl - rot (θ i - θ l) Gl)

/-- With `B_t = Rot(θ_t) B` and `B_t⁻¹ = B⁻¹ Rot(-θ_t)`, the matrix `(B_k - B_i) B_k⁻¹` of (2.58)
is `I - Rot(θ_i - θ_k)`. Only `B B⁻¹ = I` is used. -/
theorem layerBasis_change (θ : ι → ℝ) (B Binv : ℂ → ℂ) (hB : ∀ v, B (Binv v) = v) (i k : ι)
    (G : ℂ) :
    rot (θ k) (B (Binv (rot (-θ k) G))) - rot (θ i) (B (Binv (rot (-θ k) G)))
      = G - rot (θ i - θ k) G := by
  rw [hB, rot_rot_neg, rot_rot, sub_eq_add_neg (θ i) (θ k)]

section hop

variable (θ : ι → ℝ) (q Kt : ℂ) (i k l : ι) (Gi Gk Gl : ℂ)

/-- Step 1(b), first display: `ζ_x = (q + G_k + G_l) - c_x` with the point
`c_x = K̃_i + Rot(θ_i - θ_k) G_k + Rot(θ_i - θ_l) G_l = K̃_i + B_i (B_k⁻¹ G_k + B_l⁻¹ G_l)`. -/
theorem momentum_sub_shifted :
    q + Gk + Gl - shifted θ q Kt i k l Gk Gl
      = rot (θ i) Kt + rot (θ i - θ k) Gk + rot (θ i - θ l) Gl := by
  unfold shifted
  ring

/-- Step 1(b): `ξ - ζ_y = Rot(θ_k - θ_i) (ξ - ζ_x)`. The entry keeps the `K`-point copy: the
point from which `ζ_y` is measured is the rotated copy of the point from which `ζ_x` is
measured. -/
theorem hop_center :
    q + Gi + Gk + Gl - shifted θ q Kt k i l Gi Gl
      = rot (θ k - θ i) (q + Gi + Gk + Gl - shifted θ q Kt i k l Gk Gl) := by
  have key : q + Gi + Gk + Gl - shifted θ q Kt i k l Gk Gl
      = Gi + rot (θ i) Kt + rot (θ i - θ k) Gk + rot (θ i - θ l) Gl := by
    unfold shifted
    ring
  have e1 : rot (θ k - θ i) (rot (θ i) Kt) = rot (θ k) Kt := by
    rw [rot_rot, sub_add_cancel]
  have e2 : rot (θ k - θ i) (rot (θ i - θ k) Gk) = Gk := by
    rw [rot_rot, sub_add_sub_cancel, sub_self, rot_zero_angle]
  have e3 : rot (θ k - θ i) (rot (θ i - θ l) Gl) = rot (θ k - θ l) Gl := by
    rw [rot_rot, sub_add_sub_cancel]
  rw [key, rot_add, rot_add, rot_add, e1, e2, e3]
  unfold shifted
  ring

/-- Step 1(b), equation (hop): `ζ_y - ζ_x = (I - Rot(θ_k - θ_i)) (ξ - ζ_x)`. -/
theorem hop_identity :
    shifted θ q Kt k i l Gi Gl - shifted θ q Kt i k l Gk Gl
      = (q + Gi + Gk + Gl - shifted θ q Kt i k l Gk Gl)
        - rot (θ k - θ i) (q + Gi + Gk + Gl - shifted θ q Kt i k l Gk Gl) := by
  rw [← hop_center]
  ring

/-- Step 1(b), equation (hop): `‖ζ_y - ζ_x‖ = 2 |sin((θ_i - θ_k)/2)| ‖ξ - ζ_x‖`. -/
theorem norm_hop :
    ‖shifted θ q Kt k i l Gi Gl - shifted θ q Kt i k l Gk Gl‖
      = 2 * |Real.sin ((θ i - θ k) / 2)|
        * ‖q + Gi + Gk + Gl - shifted θ q Kt i k l Gk Gl‖ := by
  rw [hop_identity, norm_sub_rot, abs_sin_half_sub_comm]

/-- Step 1(b), equation (hop): if `‖ξ‖ ≤ τ`, then
`‖ζ_y - ζ_x‖ ≤ 2 |sin((θ_i - θ_k)/2)| (τ + ‖ζ_x‖)`. -/
theorem norm_hop_le (τ : ℝ) (hξ : ‖q + Gi + Gk + Gl‖ ≤ τ) :
    ‖shifted θ q Kt k i l Gi Gl - shifted θ q Kt i k l Gk Gl‖
      ≤ 2 * |Real.sin ((θ i - θ k) / 2)| * (τ + ‖shifted θ q Kt i k l Gk Gl‖) := by
  rw [norm_hop]
  have h := norm_sub_le (q + Gi + Gk + Gl) (shifted θ q Kt i k l Gk Gl)
  have hs : 0 ≤ 2 * |Real.sin ((θ i - θ k) / 2)| := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) hs

/-- Step 2, the display: if `‖ξ‖ ≤ τ` and `‖ζ_x‖ ≤ W`, then
`| ‖ζ_y‖ - ‖ζ_x‖ | ≤ 2 |sin((θ_i - θ_k)/2)| (τ + W)`. One nonzero interlayer entry changes the
length of the shifted momentum by at most this much. -/
theorem abs_norm_shifted_sub_le (τ W : ℝ) (hξ : ‖q + Gi + Gk + Gl‖ ≤ τ)
    (hx : ‖shifted θ q Kt i k l Gk Gl‖ ≤ W) :
    |‖shifted θ q Kt k i l Gi Gl‖ - ‖shifted θ q Kt i k l Gk Gl‖|
      ≤ 2 * |Real.sin ((θ i - θ k) / 2)| * (τ + W) := by
  have h1 := abs_norm_sub_norm_le (shifted θ q Kt k i l Gi Gl) (shifted θ q Kt i k l Gk Gl)
  have h2 := norm_hop_le θ q Kt i k l Gi Gk Gl τ hξ
  have hs : 0 ≤ 2 * |Real.sin ((θ i - θ k) / 2)| := by positivity
  have h3 : 2 * |Real.sin ((θ i - θ k) / 2)| * (τ + ‖shifted θ q Kt i k l Gk Gl‖)
      ≤ 2 * |Real.sin ((θ i - θ k) / 2)| * (τ + W) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  linarith

end hop

section dirac

variable (Λ : AddSubgroup ℂ) (K0 : Set ℂ)

/-- If `K0` is invariant under the translations of the lattice `Λ`, then the distance to `K0`
does not change under such a translation. -/
theorem infDist_sub_lattice (hK : ∀ p ∈ K0, ∀ g ∈ Λ, p + g ∈ K0) (p g : ℂ) (hg : g ∈ Λ) :
    infDist (p - g) K0 = infDist p K0 := by
  have hiso : Isometry (fun z : ℂ ↦ z - g) :=
    Isometry.of_dist_eq fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
  have himg : (fun z : ℂ ↦ z - g) '' K0 = K0 := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [sub_eq_add_neg] using hK w hw (-g) (Λ.neg_mem hg)
    · intro hz
      exact ⟨z + g, hK z hz g hg, by simp⟩
  have h := infDist_image hiso (x := p) (t := K0)
  rwa [himg] at h

/-- The Dirac distance `dist(ξ - G_i', 𝒦_i)` of a label of layer `i`, for `G_i' ∈ ℛ_i^*`, is the
distance of `Rot(-θ_i) ξ` to the `K`-points of the unrotated layer. -/
theorem diracDist_eq (hK : ∀ p ∈ K0, ∀ g ∈ Λ, p + g ∈ K0) (θ : ι → ℝ) (i : ι) (ξ Gi : ℂ)
    (hGi : Gi ∈ layerSet θ (Λ : Set ℂ) i) :
    infDist (ξ - Gi) (layerSet θ K0 i) = infDist (rot (-θ i) ξ) K0 := by
  obtain ⟨g, hg, rfl⟩ := hGi
  unfold layerSet
  rw [infDist_rot_image, rot_sub, rot_neg_rot]
  exact infDist_sub_lattice Λ K0 hK _ g hg

/-- Step 1(a), equation (hopd): a nonzero interlayer entry between a label of layer `i` with
momentum `ξ - G_i'` and a label of layer `k` with momentum `ξ - G_k` changes the Dirac distance
by at most `2 |sin((θ_i - θ_k)/2)| ‖ξ‖`. -/
theorem abs_diracDist_sub_le (hK : ∀ p ∈ K0, ∀ g ∈ Λ, p + g ∈ K0) (θ : ι → ℝ) (i k : ι)
    (ξ Gi Gk : ℂ) (hGi : Gi ∈ layerSet θ (Λ : Set ℂ) i) (hGk : Gk ∈ layerSet θ (Λ : Set ℂ) k) :
    |infDist (ξ - Gi) (layerSet θ K0 i) - infDist (ξ - Gk) (layerSet θ K0 k)|
      ≤ 2 * |Real.sin ((θ i - θ k) / 2)| * ‖ξ‖ := by
  rw [diracDist_eq Λ K0 hK θ i ξ Gi hGi, diracDist_eq Λ K0 hK θ k ξ Gk hGk]
  have hd : dist (rot (-θ i) ξ) (rot (-θ k) ξ) = 2 * |Real.sin ((θ i - θ k) / 2)| * ‖ξ‖ := by
    have e : rot (-θ k) ξ = rot (θ i - θ k) (rot (-θ i) ξ) := by
      rw [rot_rot]
      congr 1
      ring
    rw [dist_eq_norm, e, norm_sub_rot, norm_rot]
  rw [← hd]
  have h1 := infDist_le_infDist_add_dist (s := K0) (x := rot (-θ i) ξ) (y := rot (-θ k) ξ)
  have h2 := infDist_le_infDist_add_dist (s := K0) (x := rot (-θ k) ξ) (y := rot (-θ i) ξ)
  rw [dist_comm] at h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

end dirac

end WTruncation
