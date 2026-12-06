import DosProofs.UnitaryCovariance

/-!
# The algebraic core of the Combes–Thomas estimate (Lemma S2.8 and the proof of Lemma 2.5)

* `resolvent_identity`: the second resolvent identity `R - R' = R (a - a') R'`.
* `combes_thomas_norm`: if `R` is the resolvent of `a` at `z` with `‖R‖ ≤ 1/η`, `B` is invertible
  and `‖B a B⁻¹ - a‖ ≤ η/2`, then `‖B R B⁻¹‖ ≤ 2/η`.
* `combes_thomas_entry`: for a bounded operator on a Hilbert space with a Hilbert basis and
  `B e_x = β_x e_x`, `β_x > 0`, the entries of the resolvent satisfy
  `|[R]_{x,y}| ≤ (2/η) β_y/β_x`.
* `combes_thomas_entry_exp`: with `β_x = e^{γ d(x)}`, `|[R]_{x,y}| ≤ (2/η) e^{-γ(d(x) - d(y))}`.

The weight `B` is a bounded invertible operator here. The estimate `‖B a B⁻¹ - a‖ ≤ η/2` is a
hypothesis; in the manuscript it comes from the decay of the entries and the Schur test.
-/

namespace DosProofs

open ComplexConjugate

theorem resolvent_identity {R : Type*} [Ring R] {a a' r r' z : R} (hr : r * (z - a) = 1)
    (hr' : (z - a') * r' = 1) : r - r' = r * (a - a') * r' := by
  calc r - r' = r * ((z - a') * r') - r * (z - a) * r' := by rw [hr, hr', mul_one, one_mul]
    _ = r * (a - a') * r' := by noncomm_ring

theorem combes_thomas_norm {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {a b binv r : A}
    {z : ℂ} {η : ℝ} (hη : 0 < η) (hb : binv * b = 1) (hb' : b * binv = 1)
    (hr : r * (algebraMap ℂ A z - a) = 1) (hr' : (algebraMap ℂ A z - a) * r = 1)
    (hrn : ‖r‖ ≤ 1 / η) (hD : ‖b * a * binv - a‖ ≤ η / 2) :
    ‖b * r * binv‖ ≤ 2 / η := by
  obtain ⟨zz, hzz⟩ : ∃ zz : A, zz = algebraMap ℂ A z := ⟨_, rfl⟩
  have hzc : b * zz = zz * b := by rw [hzz]; exact (Algebra.commutes z b).symm
  rw [← hzz] at hr hr'
  obtain ⟨D, hDdef⟩ : ∃ D : A, D = b * a * binv - a := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : A, X = b * r * binv := ⟨_, rfl⟩
  rw [← hDdef] at hD
  rw [← hX]
  have e : b * zz * binv = zz := by rw [hzc, mul_assoc, hb', mul_one]
  have h0 : zz - a - D = b * (zz - a) * binv := by
    rw [hDdef, mul_sub, sub_mul, e]; abel
  have h1 : X * (zz - a - D) = 1 := by
    rw [h0, hX]
    calc b * r * binv * (b * (zz - a) * binv)
        = b * r * (binv * b) * (zz - a) * binv := by noncomm_ring
      _ = b * (r * (zz - a)) * binv := by rw [hb]; noncomm_ring
      _ = 1 := by rw [hr, mul_one, hb']
  have h2 : X * (zz - a) = 1 + X * D := by
    rw [mul_sub] at h1
    exact sub_eq_iff_eq_add.mp h1
  have h3 : X = r + X * D * r := by
    calc X = X * ((zz - a) * r) := by rw [hr', mul_one]
      _ = X * (zz - a) * r := by rw [mul_assoc]
      _ = r + X * D * r := by rw [h2, add_mul, one_mul]
  have h4 : ‖r + X * D * r‖ ≤ 1 / η + ‖X‖ / 2 := by
    have h5 : ‖X * D * r‖ ≤ ‖X‖ * (η / 2) * (1 / η) :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left hD (norm_nonneg _))) hrn (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (by positivity)))
    have h6 : ‖X‖ * (η / 2) * (1 / η) = ‖X‖ / 2 := by field_simp
    calc ‖r + X * D * r‖ ≤ ‖r‖ + ‖X * D * r‖ := norm_add_le _ _
      _ ≤ 1 / η + ‖X‖ / 2 := by rw [← h6]; exact add_le_add hrn h5
  have h7 : ‖X‖ ≤ 1 / η + ‖X‖ / 2 := by
    calc ‖X‖ = ‖r + X * D * r‖ := congrArg norm h3
      _ ≤ _ := h4
  have h8 : 2 / η = 2 * (1 / η) := by ring
  rw [h8]
  linarith

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {X : Type*}

/-- **Combes–Thomas estimate for the entries of the resolvent.** -/
theorem combes_thomas_entry (b : HilbertBasis X ℂ H) {T R B Binv : H →L[ℂ] H} {z : ℂ} {η : ℝ}
    (hη : 0 < η) (β : X → ℝ) (hβ : ∀ x, 0 < β x) (hBsa : IsSelfAdjoint B)
    (hB : ∀ x, B (b x) = (β x : ℂ) • b x) (hBinv : ∀ x, Binv (b x) = ((β x)⁻¹ : ℂ) • b x)
    (hinv : Binv * B = 1) (hinv' : B * Binv = 1)
    (hr : R * (algebraMap ℂ (H →L[ℂ] H) z - T) = 1)
    (hr' : (algebraMap ℂ (H →L[ℂ] H) z - T) * R = 1)
    (hrn : ‖R‖ ≤ 1 / η) (hD : ‖B * T * Binv - T‖ ≤ η / 2) (x y : X) :
    ‖inner ℂ (b x) (R (b y))‖ ≤ 2 / η * (β y / β x) := by
  have hX := combes_thomas_norm hη hinv hinv' hr hr' hrn hD
  have hadj : ContinuousLinearMap.adjoint B = B := ContinuousLinearMap.isSelfAdjoint_iff'.mp hBsa
  have h1 : inner ℂ (b x) ((B * R * Binv) (b y))
      = (β x : ℂ) * ((β y : ℂ)⁻¹ * inner ℂ (b x) (R (b y))) := by
    have h2 := ContinuousLinearMap.adjoint_inner_right B (b x) (R (Binv (b y)))
    rw [hadj] at h2
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h2, hB, hBinv, map_smul, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal]
  have h3 : ‖inner ℂ (b x) ((B * R * Binv) (b y))‖ ≤ ‖B * R * Binv‖ := by
    calc ‖inner ℂ (b x) ((B * R * Binv) (b y))‖ ≤ ‖b x‖ * ‖(B * R * Binv) (b y)‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖b x‖ * (‖B * R * Binv‖ * ‖b y‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖B * R * Binv‖ := by
          rw [b.orthonormal.norm_eq_one, b.orthonormal.norm_eq_one, one_mul, mul_one]
  rw [h1, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (hβ x).le, Real.norm_of_nonneg (hβ y).le] at h3
  have hx := hβ x
  have hy := hβ y
  have h4 : ‖inner ℂ (b x) (R (b y))‖
      = β x * ((β y)⁻¹ * ‖inner ℂ (b x) (R (b y))‖) * (β y / β x) := by
    field_simp
  rw [h4]
  exact mul_le_mul_of_nonneg_right (h3.trans hX) (div_pos hy hx).le

/-- The Combes–Thomas estimate with the exponential weight `β_x = e^{γ d(x)}`. -/
theorem combes_thomas_entry_exp (b : HilbertBasis X ℂ H) {T R B Binv : H →L[ℂ] H} {z : ℂ}
    {η : ℝ} (hη : 0 < η) (γ : ℝ) (d : X → ℝ) (hBsa : IsSelfAdjoint B)
    (hB : ∀ x, B (b x) = (Real.exp (γ * d x) : ℂ) • b x)
    (hBinv : ∀ x, Binv (b x) = ((Real.exp (γ * d x))⁻¹ : ℂ) • b x)
    (hinv : Binv * B = 1) (hinv' : B * Binv = 1)
    (hr : R * (algebraMap ℂ (H →L[ℂ] H) z - T) = 1)
    (hr' : (algebraMap ℂ (H →L[ℂ] H) z - T) * R = 1)
    (hrn : ‖R‖ ≤ 1 / η) (hD : ‖B * T * Binv - T‖ ≤ η / 2) (x y : X) :
    ‖inner ℂ (b x) (R (b y))‖ ≤ 2 / η * Real.exp (-(γ * (d x - d y))) := by
  have h := combes_thomas_entry b hη (fun x ↦ Real.exp (γ * d x)) (fun x ↦ Real.exp_pos _) hBsa
    hB hBinv hinv hinv' hr hr' hrn hD x y
  have h1 : Real.exp (γ * d y) / Real.exp (γ * d x) = Real.exp (-(γ * (d x - d y))) := by
    rw [← Real.exp_sub]; ring_nf
  rwa [h1] at h

end Hilbert

end DosProofs
