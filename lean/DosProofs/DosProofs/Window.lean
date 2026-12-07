import DosProofs.Covariance

/-!
# The window and the cutoff under the translation of the labels (Proposition 2.3 (i), (iii))

`rot φ z = e^{iφ} z` is the rotation of the plane by `φ`. For a label `x = (G, sβ)` and a point
`Kt` (the point `K` or `K'` of the unrotated layer),

  `zeta θ q Kt x = q - Rot(θ_s) Kt + ∑_t (G_t - Rot(θ_s - θ_t) G_t)`

is the shifted momentum of (2.57); for `G_t = B_t n_t` this is
`q - K̃_s + ∑_{t ≠ s} (B_t - B_s) B_t^{-1} G_t`.

* `zeta_shift`: if `g t = Rot(θ_t) w_t` with `∑_t w_t = 0`, then the shifted momentum of `Φx` at
  `q` is the shifted momentum of `x` at `q + ∑_t g t`. In Proposition 2.3, `w_j = -Bn`,
  `w_k = Bn`, `w_l = 0`, so that `∑_t g t = (B_k - B_j) n = G`.
* `mem_window_shift`: hence `x ∈ 𝒲^*(q + G, W)` if and only if `Φx ∈ 𝒲^*(q, W)`.
* `shift_lt_of_lt`, `lt_of_shift_lt`: if `‖g t‖ ≤ ℓ` for all `t`, the labels with all components
  shorter than `L - ℓ` are mapped by `Φ` to labels with all components shorter than `L`, and a
  label whose image has all components shorter than `L` has all components shorter than `L + ℓ`.
-/

namespace DosProofs

open Complex Finset

/-- Rotation of the plane by the angle `φ`. -/
noncomputable def rot (φ : ℝ) (z : ℂ) : ℂ := exp (φ * I) * z

theorem rot_add (φ ψ : ℝ) (z : ℂ) : rot (φ + ψ) z = rot φ (rot ψ z) := by
  unfold rot
  rw [← mul_assoc, ← exp_add]
  push_cast
  ring_nf

theorem rot_zero_angle (z : ℂ) : rot 0 z = z := by
  simp [rot]

theorem rot_sub_self_apply (φ ψ : ℝ) (w : ℂ) : rot (φ - ψ) (rot ψ w) = rot φ w := by
  rw [← rot_add]; ring_nf

theorem rot_finset_sum {ι : Type*} (s : Finset ι) (φ : ℝ) (f : ι → ℂ) :
    rot φ (∑ t ∈ s, f t) = ∑ t ∈ s, rot φ (f t) := by
  unfold rot
  rw [mul_sum]

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]

/-- The shifted momentum `ζ_x` of (2.57). -/
noncomputable def zeta (θ : ι → ℝ) (q Kt : ℂ) (x : Label ι A) : ℂ :=
  q - rot (θ x.lay) Kt + ∑ t, (x.G t - rot (θ x.lay - θ t) (x.G t))

/-- **Proposition 2.3 (i), the shifted momenta.** If `g t = Rot(θ_t) w_t` and `∑_t w_t = 0`,
then `ζ_{Φx}(q) = ζ_x(q + ∑_t g t)`. -/
theorem zeta_shift (θ : ι → ℝ) (q Kt : ℂ) (w : ι → ℂ) (hw : ∑ t, w t = 0) (x : Label ι A) :
    zeta θ q Kt (x.shift fun t ↦ rot (θ t) (w t)) = zeta θ (q + ∑ t, rot (θ t) (w t)) Kt x := by
  unfold zeta
  simp only [Label.shift_lay]
  have hterm : ∀ t, (x.shift fun t ↦ rot (θ t) (w t)).G t
        - rot (θ x.lay - θ t) ((x.shift fun t ↦ rot (θ t) (w t)).G t)
      = (x.G t - rot (θ x.lay - θ t) (x.G t)) + (rot (θ t) (w t) - rot (θ x.lay) (w t)) := by
    intro t
    by_cases ht : t = x.lay
    · subst ht; simp [Label.shift]
    · rw [Label.shift_G_of_ne _ x ht]
      have h1 : rot (θ x.lay - θ t) (x.G t + rot (θ t) (w t))
          = rot (θ x.lay - θ t) (x.G t) + rot (θ x.lay) (w t) := by
        rw [← rot_sub_self_apply (θ x.lay) (θ t) (w t)]
        unfold rot; ring
      rw [h1]; ring
  simp only [hterm, sum_add_distrib, sum_sub_distrib]
  rw [← rot_finset_sum, hw]
  simp only [rot, mul_zero, sub_zero]
  ring

/-- **Proposition 2.3 (i), the windows.** With `G = ∑_t g t` as in `zeta_shift`, a label `x`
lies in the window at `q + G` if and only if `Φx` lies in the window at `q`. -/
theorem mem_window_shift (θ : ι → ℝ) (q Kt : ℂ) (w : ι → ℂ) (hw : ∑ t, w t = 0) (W : ℝ)
    (x : Label ι A) :
    ‖zeta θ q Kt (x.shift fun t ↦ rot (θ t) (w t))‖ < W
      ↔ ‖zeta θ (q + ∑ t, rot (θ t) (w t)) Kt x‖ < W := by
  rw [zeta_shift θ q Kt w hw x]

omit [Fintype ι] in
/-- **Proposition 2.3 (iii), first inclusion.** -/
theorem shift_lt_of_lt (g : ι → ℂ) (ℓ L : ℝ) (hg : ∀ t, ‖g t‖ ≤ ℓ) (hℓ : 0 ≤ ℓ) (x : Label ι A)
    (hx : ∀ t, ‖x.G t‖ < L - ℓ) (t : ι) : ‖(x.shift g).G t‖ < L := by
  by_cases ht : t = x.lay
  · have := hx t
    simp only [Label.shift, ht, ite_true] at this ⊢
    linarith
  · rw [Label.shift_G_of_ne g x ht]
    have h1 := norm_add_le (x.G t) (g t)
    have h2 := hx t
    have h3 := hg t
    linarith

omit [Fintype ι] in
/-- **Proposition 2.3 (iii), second inclusion.** -/
theorem lt_of_shift_lt (g : ι → ℂ) (ℓ L : ℝ) (hg : ∀ t, ‖g t‖ ≤ ℓ) (hℓ : 0 ≤ ℓ) (x : Label ι A)
    (hx : ∀ t, ‖(x.shift g).G t‖ < L) (t : ι) : ‖x.G t‖ < L + ℓ := by
  by_cases ht : t = x.lay
  · have := hx t
    simp only [Label.shift, ht, ite_true] at this ⊢
    linarith
  · have h0 := hx t
    rw [Label.shift_G_of_ne g x ht] at h0
    have h1 : ‖x.G t‖ ≤ ‖x.G t + g t‖ + ‖g t‖ := by
      have := norm_sub_le (x.G t + g t) (g t)
      simpa using this
    have h3 := hg t
    linarith

end DosProofs
