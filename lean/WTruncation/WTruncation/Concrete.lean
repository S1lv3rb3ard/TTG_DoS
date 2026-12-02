import WTruncation.Entry
import WTruncation.Cone

/-!
# The entry bound for the labels, momenta and entries of the manuscript

This file joins Steps 1 to 3 (labels and rings) with the entry bound of `WTruncation.Entry`.

**Labels.** `ι` is the finite set of layers and `θ : ι → ℝ` the twist angles. A label `x` has a
layer `lay x` and reciprocal lattice vectors `G x t ∈ ℛ_t^* = Rot(θ_t) Λ`, one for each layer
`t`, with `G x (lay x) = 0`. For the trilayer this is `x = ((G_k, G_l), iα)` with `i = lay x`;
the sublattice `α` does not enter the momenta, so two labels may have the same `lay` and `G`.

* `mom q G x = q + ∑ t, G x t` is the momentum `q + G_k + G_l` of the label.
* `zeta θ q Kt lay G x = q - Rot(θ_i) Kt + ∑ t, (G x t - Rot(θ_i - θ_t) (G x t))` is the shifted
  momentum `ζ_x` of (2.58); `zeta_eq_shifted` identifies it with `shifted` of `WTruncation.Hop`
  for three layers.
* `dirac θ q lay G K0 x = dist(mom x, 𝒦_i)` is the Dirac distance of the label.

**Entries.** `IsLayerOperator` collects the hypotheses on the operator `D + V`:

* `intra` (first line of (2.53)): a nonzero entry of the intralayer part `D` joins labels with
  the same layer and the same `G`;
* `inter` (2.54): a nonzero entry of the interlayer part `V` joins labels `x`, `y` of two
  different layers `i`, `k` with `G y t = G x t` for the other layers `t` and
  `‖ξ‖ ≤ τ`, `ξ = q + G y i + ∑ t, G x t` (`InterHop`);
* `angle`: `2 |sin((θ_i - θ_k)/2)| ≤ s` for every pair of layers joined by a nonzero entry.

**Result.** `entry_bound`: eq. (entry) of the addendum with `c = 5` and
`N_W = ⌊(W - W₀) / (s (τ + W))⌋`, for a label in the window (`χ = 1`) and for a label with Dirac
distance at least `W` (`χ = 0`). The hypothesis (H1) enters in operator form (`hgap`); it is
derived from the blocks in `WTruncation.Gap`.
-/

namespace WTruncation

open scoped InnerProductSpace

open Complex Metric

section Labels

variable {ι Ω : Type*} [Fintype ι]

theorem rot_zero (φ : ℝ) : rot φ 0 = 0 := by
  simp [rot]

theorem rot_sum (φ : ℝ) (f : ι → ℂ) : rot φ (∑ t, f t) = ∑ t, rot φ (f t) := by
  unfold rot
  rw [Finset.mul_sum]

/-- If `v` arises from `u` by moving the entry at `k` to an entry at `i`, the sums differ by
`v i - u k`. -/
theorem sum_swap {i k : ι} (hik : i ≠ k) (u v : ι → ℂ) (hu : u i = 0) (hv : v k = 0)
    (h : ∀ t, t ≠ i → t ≠ k → v t = u t) : ∑ t, v t = ∑ t, u t + v i - u k := by
  classical
  have key : ∀ t, v t = u t + (if t = i then v i else 0) - (if t = k then u k else 0) := by
    intro t
    by_cases hti : t = i
    · subst hti
      simp [hik, hu]
    · by_cases htk : t = k
      · subst htk
        simp [hti, hv]
      · simp [hti, htk, h t hti htk]
  calc ∑ t, v t
      = ∑ t, (u t + (if t = i then v i else 0) - (if t = k then u k else 0)) :=
        Finset.sum_congr rfl fun t _ ↦ key t
    _ = ∑ t, u t + v i - u k := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]

variable (θ : ι → ℝ) (q Kt : ℂ) (lay : Ω → ι) (G : Ω → ι → ℂ)

/-- The momentum `q + G_k + G_l` of a label. -/
noncomputable def mom (x : Ω) : ℂ := q + ∑ t, G x t

/-- The shifted momentum `ζ_x = q - K̃_i + ∑_t (B_t - B_i) B_t⁻¹ G_t` of (2.58), with
`K̃_i = Rot(θ_i) Kt` and `(B_t - B_i) B_t⁻¹ = I - Rot(θ_i - θ_t)`. -/
noncomputable def zeta (x : Ω) : ℂ :=
  q - rot (θ (lay x)) Kt + ∑ t, (G x t - rot (θ (lay x) - θ t) (G x t))

/-- The `K`-point of the unrotated layer that belongs to the label: `Kt + ∑_t Rot(-θ_t) G_t`.
The momentum of the label is measured from its rotated copy, see `mom_sub_zeta`. -/
noncomputable def kpt (x : Ω) : ℂ := Kt + ∑ t, rot (-θ t) (G x t)

/-- The Dirac distance `dist(q + G_k + G_l, 𝒦_i)` of a label. -/
noncomputable def dirac (K0 : Set ℂ) (x : Ω) : ℝ :=
  infDist (mom q G x) (layerSet θ K0 (lay x))

/-- Step 1(b), first display: `ζ_x` is the displacement of the momentum from the `K`-point
`Rot(θ_i) (Kt + ∑_t Rot(-θ_t) G_t)` of layer `i`. -/
theorem mom_sub_zeta (x : Ω) :
    mom q G x - zeta θ q Kt lay G x = rot (θ (lay x)) (kpt θ Kt G x) := by
  have e : ∑ t, rot (θ (lay x)) (rot (-θ t) (G x t)) = ∑ t, rot (θ (lay x) - θ t) (G x t) :=
    Finset.sum_congr rfl fun t _ ↦ by rw [rot_rot, sub_eq_add_neg]
  unfold mom zeta kpt
  rw [rot_add, rot_sum, e, Finset.sum_sub_distrib]
  ring

/-- For three layers `i, k, l` the shifted momentum is `shifted` of `WTruncation.Hop`. -/
theorem zeta_eq_shifted [DecidableEq ι] {i k l : ι} (x : Ω) (hx : lay x = i)
    (huniv : (Finset.univ : Finset ι) = {i, k, l}) (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) :
    zeta θ q Kt lay G x = shifted θ q Kt i k l (G x k) (G x l) := by
  unfold zeta shifted
  rw [hx, huniv, Finset.sum_insert (by simp [hik, hil]), Finset.sum_insert (by simp [hkl]),
    Finset.sum_singleton, sub_self, rot_zero_angle, sub_self]
  ring

section Dirac

variable (Λ : AddSubgroup ℂ) (K0 : Set ℂ) (hK : ∀ p ∈ K0, ∀ g ∈ Λ, p + g ∈ K0) (hKt : Kt ∈ K0)
  (x : Ω) (hG : ∀ t, G x t ∈ layerSet θ (Λ : Set ℂ) t)

include hK hKt hG

theorem kpt_mem : kpt θ Kt G x ∈ K0 := by
  refine hK Kt hKt _ (sum_mem fun t _ ↦ ?_)
  obtain ⟨g, hg, hgt⟩ := hG t
  rw [← hgt, rot_neg_rot]
  exact hg

/-- Step 1(c): the Dirac distance of a label is at most `‖ζ_x‖`. -/
theorem dirac_le_norm_zeta : dirac θ q lay G K0 x ≤ ‖zeta θ q Kt lay G x‖ := by
  have hc : rot (θ (lay x)) (kpt θ Kt G x) ∈ layerSet θ K0 (lay x) :=
    ⟨_, kpt_mem θ Kt G Λ K0 hK hKt x hG, rfl⟩
  have h := infDist_le_dist_of_mem (x := mom q G x) hc
  rwa [dist_eq_norm, ← mom_sub_zeta θ q Kt lay G x, sub_sub_cancel] at h

/-- Step 1(c) and Step 2(i): if `‖ζ_x‖ ≤ ω`, the Dirac distance of the label equals `‖ζ_x‖`.
Here two different `K`-points are at least `2ω` apart. -/
theorem dirac_eq_norm_zeta (ω : ℝ) (hsep : ∀ a ∈ K0, ∀ c ∈ K0, a ≠ c → 2 * ω ≤ dist a c)
    (hx : ‖zeta θ q Kt lay G x‖ ≤ ω) :
    dirac θ q lay G K0 x = ‖zeta θ q Kt lay G x‖ := by
  have hκ := kpt_mem θ Kt G Λ K0 hK hKt x hG
  have hc : rot (θ (lay x)) (kpt θ Kt G x) ∈ layerSet θ K0 (lay x) := ⟨_, hκ, rfl⟩
  have hd : dist (mom q G x) (rot (θ (lay x)) (kpt θ Kt G x)) = ‖zeta θ q Kt lay G x‖ := by
    rw [dist_eq_norm, ← mom_sub_zeta θ q Kt lay G x, sub_sub_cancel]
  refine le_antisymm (dirac_le_norm_zeta θ q Kt lay G Λ K0 hK hKt x hG) ?_
  unfold dirac
  rw [le_infDist ⟨_, hc⟩]
  rintro c ⟨a, ha, rfl⟩
  by_cases hne : a = kpt θ Kt G x
  · rw [hne, hd]
  · have h1 : 2 * ω ≤ dist (rot (θ (lay x)) a) (rot (θ (lay x)) (kpt θ Kt G x)) := by
      rw [(isometry_rot _).dist_eq]
      exact hsep a ha _ hκ hne
    have h3 := dist_triangle (rot (θ (lay x)) a) (mom q G x) (rot (θ (lay x)) (kpt θ Kt G x))
    rw [dist_comm (rot (θ (lay x)) a) (mom q G x), hd] at h3
    linarith

end Dirac

/-- The support condition (2.54) of the interlayer entries. The labels `x`, `y` belong to two
different layers `i = lay x`, `k = lay y`, their vectors `G` agree for the other layers, and
`ξ = q + G_i' + G_k + G_l` has `‖ξ‖ ≤ τ`, where `G_i' = G y i` and `q + G_k + G_l = mom q G x`. -/
def InterHop (τ : ℝ) (x y : Ω) : Prop :=
  lay x ≠ lay y ∧ (∀ t, t ≠ lay x → t ≠ lay y → G y t = G x t) ∧
    ‖mom q G x + G y (lay x)‖ ≤ τ

section Hop

variable {q lay G} {τ : ℝ} {x y : Ω}

/-- `ξ = mom x + G y i = mom y + G x k`: the momenta of the two labels are `ξ - G_i'` and
`ξ - G_k`. -/
theorem InterHop.mom_eq (hG0 : ∀ x, G x (lay x) = 0) (h : InterHop q lay G τ x y) :
    mom q G y + G x (lay y) = mom q G x + G y (lay x) := by
  unfold mom
  rw [sum_swap h.1 (G x) (G y) (hG0 x) (hG0 y) h.2.1]
  ring

theorem InterHop.kpt_eq (hG0 : ∀ x, G x (lay x) = 0) (h : InterHop q lay G τ x y) :
    kpt θ Kt G y
      = kpt θ Kt G x + rot (-θ (lay x)) (G y (lay x)) - rot (-θ (lay y)) (G x (lay y)) := by
  unfold kpt
  rw [sum_swap h.1 (fun t ↦ rot (-θ t) (G x t)) (fun t ↦ rot (-θ t) (G y t))
    (by simp [hG0, rot]) (by simp [hG0, rot])
    (fun t h1 h2 ↦ by
      show rot (-θ t) (G y t) = rot (-θ t) (G x t)
      rw [h.2.1 t h1 h2])]
  ring

/-- Step 1(b): `ξ - ζ_y = Rot(θ_k - θ_i) (ξ - ζ_x)`. The entry keeps the `K`-point copy. -/
theorem InterHop.center (hG0 : ∀ x, G x (lay x) = 0) (h : InterHop q lay G τ x y) :
    mom q G x + G y (lay x) - zeta θ q Kt lay G y
      = rot (θ (lay y) - θ (lay x)) (mom q G x + G y (lay x) - zeta θ q Kt lay G x) := by
  have e1 : mom q G x + G y (lay x) - zeta θ q Kt lay G x
      = G y (lay x) + rot (θ (lay x)) (kpt θ Kt G x) := by
    rw [← mom_sub_zeta]
    ring
  have e2 : mom q G x + G y (lay x) - zeta θ q Kt lay G y
      = G x (lay y) + rot (θ (lay y)) (kpt θ Kt G y) := by
    rw [← h.mom_eq hG0, ← mom_sub_zeta]
    ring
  have a1 : rot (θ (lay y)) (rot (-θ (lay x)) (G y (lay x)))
      = rot (θ (lay y) - θ (lay x)) (G y (lay x)) := by
    rw [rot_rot, sub_eq_add_neg]
  have a2 : rot (θ (lay y)) (rot (-θ (lay y)) (G x (lay y))) = G x (lay y) := rot_rot_neg _ _
  have a3 : rot (θ (lay y) - θ (lay x)) (rot (θ (lay x)) (kpt θ Kt G x))
      = rot (θ (lay y)) (kpt θ Kt G x) := by
    rw [rot_rot, sub_add_cancel]
  rw [e1, e2, h.kpt_eq θ Kt hG0, rot_sub, rot_add, rot_add, a1, a2, a3]
  ring

/-- Step 1(b), equation (hop): `‖ζ_y - ζ_x‖ ≤ 2 |sin((θ_i - θ_k)/2)| (τ + ‖ζ_x‖)`. -/
theorem InterHop.norm_zeta_sub_le (hG0 : ∀ x, G x (lay x) = 0) (h : InterHop q lay G τ x y) :
    ‖zeta θ q Kt lay G y - zeta θ q Kt lay G x‖
      ≤ 2 * |Real.sin ((θ (lay x) - θ (lay y)) / 2)| * (τ + ‖zeta θ q Kt lay G x‖) := by
  have hc := h.center θ Kt hG0
  have e : zeta θ q Kt lay G y - zeta θ q Kt lay G x
      = (mom q G x + G y (lay x) - zeta θ q Kt lay G x)
        - rot (θ (lay y) - θ (lay x)) (mom q G x + G y (lay x) - zeta θ q Kt lay G x) := by
    rw [← hc]
    ring
  rw [e, norm_sub_rot, abs_sin_half_sub_comm]
  have h1 := norm_sub_le (mom q G x + G y (lay x)) (zeta θ q Kt lay G x)
  have h2 : ‖mom q G x + G y (lay x)‖ ≤ τ := h.2.2
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Step 1(a), equation (hopd): the Dirac distance changes by at most
`2 |sin((θ_i - θ_k)/2)| τ`. -/
theorem InterHop.abs_dirac_sub_le (Λ : AddSubgroup ℂ) (K0 : Set ℂ)
    (hK : ∀ p ∈ K0, ∀ g ∈ Λ, p + g ∈ K0) (hG : ∀ x t, G x t ∈ layerSet θ (Λ : Set ℂ) t)
    (hG0 : ∀ x, G x (lay x) = 0) (h : InterHop q lay G τ x y) :
    |dirac θ q lay G K0 y - dirac θ q lay G K0 x|
      ≤ 2 * |Real.sin ((θ (lay x) - θ (lay y)) / 2)| * τ := by
  have h0 := abs_diracDist_sub_le Λ K0 hK θ (lay x) (lay y) (mom q G x + G y (lay x))
    (G y (lay x)) (G x (lay y)) (hG y (lay x)) (hG x (lay y))
  have e1 : mom q G x + G y (lay x) - G y (lay x) = mom q G x := by ring
  have e2 : mom q G x + G y (lay x) - G x (lay y) = mom q G y := by
    rw [← h.mom_eq hG0]
    ring
  rw [e1, e2, abs_sub_comm] at h0
  exact h0.trans (mul_le_mul_of_nonneg_left h.2.2 (by positivity))

end Hop

end Labels

section Operator

variable {ι Ω : Type*} [Fintype ι] {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
  [CompleteSpace ℋ] {b : HilbertBasis Ω ℂ ℋ} {D V : ℋ →L[ℂ] ℋ} {θ : ι → ℝ} {q Kt : ℂ}
  {lay : Ω → ι} {G : Ω → ι → ℂ} {Λ : AddSubgroup ℂ} {K0 : Set ℂ} {τ ω W₀ W s E h ε α : ℝ}

/-- The hypotheses on the operator `D + V` (for the trilayer: `Ĥ_q^τ` of (2.53)–(2.54) with
intralayer part `D` and interlayer part `V`, `h = ‖H_inter‖`). -/
structure IsLayerOperator (b : HilbertBasis Ω ℂ ℋ) (D V : ℋ →L[ℂ] ℋ) (θ : ι → ℝ) (q : ℂ)
    (lay : Ω → ι) (G : Ω → ι → ℂ) (Λ : AddSubgroup ℂ) (K0 : Set ℂ) (τ s h : ℝ) : Prop where
  /-- The intralayer part is self-adjoint. -/
  saD : IsSelfAdjoint D
  /-- The interlayer part is self-adjoint. -/
  saV : IsSelfAdjoint V
  /-- `h` is an upper bound of the norm of the interlayer part. -/
  normV : ‖V‖ ≤ h
  /-- `G x t` is a reciprocal lattice vector of layer `t`. -/
  latt : ∀ x t, G x t ∈ layerSet θ (Λ : Set ℂ) t
  /-- A label of layer `i` carries no reciprocal lattice vector of layer `i`. -/
  own : ∀ x, G x (lay x) = 0
  /-- The `K`-points of the unrotated layer are invariant under its reciprocal lattice. -/
  inv : ∀ p ∈ K0, ∀ g ∈ Λ, p + g ∈ K0
  /-- First line of (2.53): the intralayer part is diagonal in the layer and in `G`. -/
  intra : ∀ x y, ⟪b x, D (b y)⟫_ℂ ≠ 0 → lay x = lay y ∧ G x = G y
  /-- (2.54): the support of the interlayer entries. -/
  inter : ∀ x y, ⟪b x, V (b y)⟫_ℂ ≠ 0 → InterHop q lay G τ x y
  /-- `s` bounds `2 |sin((θ_i - θ_k)/2)|` over the pairs of layers joined by an entry. -/
  angle : ∀ x y, ⟪b x, V (b y)⟫_ℂ ≠ 0 → 2 * |Real.sin ((θ (lay x) - θ (lay y)) / 2)| ≤ s

/-- **Eq. (entry) of the addendum, with `c = 5`.** Let `N_W = ⌊(W - W₀) / (s (τ + W))⌋`.

* `χ = 1`: if the label `x₀` lies in the window, `‖ζ_{x₀}‖ < W`, the entries at `x₀` of
  `δ_ε(E - Ĥ)` and of `δ_ε(E - P_W Ĥ P_W)` differ by at most `entryBound α h ε N_W`, where `P_W`
  is the projection onto the window `{x : ‖ζ_x‖ < W}`.
* `χ = 0`: if the Dirac distance of `x₀` is at least `W`, the entry at `x₀` of `δ_ε(E - Ĥ)` is
  at most `entryBound α h ε N_W`.

`hgap` is (H1) in operator form. `W ≤ ω` is used only through `dirac_eq_norm_zeta`. -/
theorem entry_bound (hH : IsLayerOperator b D V θ q lay G Λ K0 τ s h) (hKt : Kt ∈ K0)
    (hsep : ∀ a ∈ K0, ∀ c ∈ K0, a ≠ c → 2 * ω ≤ dist a c)
    (hh : 0 < h) (hε : 0 < ε) (hεh : ε ≤ h) (hα : 0 < α) (hs : 0 < s) (hτ : 0 ≤ τ)
    (hW : 0 < W) (hWω : W ≤ ω)
    (hgap : ∀ ψ : ℋ, proj b {x | W₀ ≤ dirac θ q lay G K0 x} ψ = ψ →
      (2 + α) * h * ‖ψ‖ ≤ ‖(E : ℂ) • ψ - D ψ‖)
    (x₀ : Ω) :
    (‖zeta θ q Kt lay G x₀‖ < W →
      ‖⟪b x₀, cfc (gaussC ε E) (D + V) (b x₀)⟫_ℂ
          - ⟪b x₀, cfc (gaussC ε E)
              (proj b {x | ‖zeta θ q Kt lay G x‖ < W} * (D + V)
                * proj b {x | ‖zeta θ q Kt lay G x‖ < W}) (b x₀)⟫_ℂ‖
        ≤ entryBound α h ε (ringCount W₀ W (s * (τ + W)))) ∧
    (W ≤ dirac θ q lay G K0 x₀ →
      ‖⟪b x₀, cfc (gaussC ε E) (D + V) (b x₀)⟫_ℂ‖
        ≤ entryBound α h ε (ringCount W₀ W (s * (τ + W)))) := by
  have hDV : IsSelfAdjoint (D + V) := hH.saD.add hH.saV
  have hw0 : 0 < s * (τ + W) := by positivity
  by_cases hN : ringCount W₀ W (s * (τ + W)) = 0
  · rw [hN]
    constructor
    · intro _
      have hc := compression_isSelfAdjoint
        (proj_isSelfAdjoint (b := b) {x | ‖zeta θ q Kt lay G x‖ < W}) hDV
      simpa using entry_trivial (b := b) (α := α) hDV hc hε hεh E x₀ (χ := 1) (by simp)
    · intro _
      simpa using entry_trivial (b := b) (α := α) hDV hDV hε hεh E x₀ (χ := 0) (by simp)
  · have hWW := lt_of_ringCount_ne_zero hw0 hN
    have hwidth := width_le hw0 hN
    have hDd : ∀ x y, ⟪b x, D (b y)⟫_ℂ ≠ 0 → dirac θ q lay G K0 x = dirac θ q lay G K0 y := by
      intro x y hxy
      obtain ⟨h1, h2⟩ := hH.intra x y hxy
      unfold dirac mom
      rw [h1, h2]
    have hDz : ∀ x y, ⟪b x, D (b y)⟫_ℂ ≠ 0 →
        ‖zeta θ q Kt lay G x‖ = ‖zeta θ q Kt lay G y‖ := by
      intro x y hxy
      obtain ⟨h1, h2⟩ := hH.intra x y hxy
      unfold zeta
      rw [h1, h2]
    have hVd : ∀ x y, ⟪b x, V (b y)⟫_ℂ ≠ 0 →
        |dirac θ q lay G K0 y - dirac θ q lay G K0 x|
          ≤ (W - W₀) / ringCount W₀ W (s * (τ + W)) := by
      intro x y hxy
      have h1 := (hH.inter x y hxy).abs_dirac_sub_le θ Λ K0 hH.inv hH.latt hH.own
      have h2 := mul_le_mul (hH.angle x y hxy) (show τ ≤ τ + W by linarith) hτ hs.le
      linarith
    have hVz : ∀ x y, ⟪b x, V (b y)⟫_ℂ ≠ 0 → ‖zeta θ q Kt lay G x‖ < W →
        |‖zeta θ q Kt lay G y‖ - ‖zeta θ q Kt lay G x‖|
          ≤ (W - W₀) / ringCount W₀ W (s * (τ + W)) := by
      intro x y hxy hx
      have h1 := (hH.inter x y hxy).norm_zeta_sub_le θ Kt hH.own
      have h2 := mul_le_mul (hH.angle x y hxy)
        (show τ + ‖zeta θ q Kt lay G x‖ ≤ τ + W by linarith) (by positivity) hs.le
      have h3 := abs_norm_sub_norm_le (zeta θ q Kt lay G y) (zeta θ q Kt lay G x)
      linarith
    have hzd : ∀ x, ‖zeta θ q Kt lay G x‖ < W →
        dirac θ q lay G K0 x = ‖zeta θ q Kt lay G x‖ := fun x hx ↦
      dirac_eq_norm_zeta θ q Kt lay G Λ K0 hH.inv hKt x (hH.latt x) ω hsep (hx.le.trans hWω)
    exact ⟨fun hx₀ ↦ entry_window hH.saD hH.saV hH.normV hh hε hεh hα hN hWW hDd hDz hVd hVz
        hzd hgap hx₀,
      fun hx₀ ↦ entry_outside hH.saD hH.saV hH.normV hh hε hεh hα hN hWW hDd hVd hgap hx₀⟩

end Operator

end WTruncation
