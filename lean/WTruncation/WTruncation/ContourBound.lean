import WTruncation.Resolvent
import WTruncation.Gaussian

/-!
# Step 5: the bound for the difference of two operators

`a₁`, `a₂` are self-adjoint elements of a unital C*-algebra `A` with `‖a₁‖, ‖a₂‖ < L`, and `Φ` is
a continuous linear map on `A` (later: `Φ x = P x P` for a projection `P`). The contour is the
boundary of the rectangle `[-L, L] × [-ε, ε]`.

* `res_sub_res`: the resolvent identity.
* `continuous_res_comp`: the resolvent is continuous along a path at positive distance from the
  spectrum.
* `contour_bound`: if `‖Φ (R_z(a₁) - R_z(a₂))‖` is at most `Gp` on the part of the horizontal
  sides with `|E - Re z| < a`, at most `Gm` on the horizontal sides, and at most `Gv` on the
  vertical sides, then
  `2 π ‖Φ (δ_ε(E - a₁) - δ_ε(E - a₂))‖ ≤ 2 e^{1/2} (Gp + Gm exp(-a² / (2 ε²)))
      + 2 ε e^{1/2} Gv (δ_ε(E - L) + δ_ε(E + L))`.
-/

namespace WTruncation

open Complex MeasureTheory Set Function Filter Topology

variable {A : Type*} [CStarAlgebra A]

/-- The resolvent identity. -/
theorem res_sub_res (a : A) [IsStarNormal a] {z w : ℂ} (hz : ∀ t ∈ spectrum ℂ a, z ≠ t)
    (hw : ∀ t ∈ spectrum ℂ a, w ≠ t) :
    res a z - res a w = (w - z) • (res a z * res a w) := by
  have h1 := res_mul_sub a hz
  have h2 := sub_mul_res a hw
  have e : res a z - res a w = res a z * ((algebraMap ℂ A w - a) * res a w)
      - (res a z * (algebraMap ℂ A z - a)) * res a w := by
    rw [h1, h2, mul_one, one_mul]
  rw [e, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_smul,
    mul_assoc]
  abel

/-- The resolvent is continuous along a path that stays at distance at least `d > 0` from the
spectrum. -/
theorem continuous_res_comp (a : A) [IsStarNormal a] (γ : ℝ → ℂ) (hγ : Continuous γ) {d : ℝ}
    (hd : 0 < d) (h : ∀ s, ∀ t ∈ spectrum ℂ a, d ≤ ‖γ s - t‖) :
    Continuous fun s ↦ res a (γ s) := by
  have hne : ∀ s, ∀ t ∈ spectrum ℂ a, γ s ≠ t := fun s t ht e ↦ by
    have h' := h s t ht
    rw [e, sub_self, norm_zero] at h'
    linarith
  have hL : ∀ s s', ‖res a (γ s') - res a (γ s)‖ ≤ (1 / d) ^ 2 * ‖γ s - γ s'‖ := by
    intro s s'
    rw [res_sub_res a (hne s') (hne s), norm_smul]
    have h1 : ‖res a (γ s') * res a (γ s)‖ ≤ 1 / d * (1 / d) :=
      (norm_mul_le _ _).trans (mul_le_mul (norm_res_le a hd (h s')) (norm_res_le a hd (h s))
        (norm_nonneg _) (by positivity))
    calc ‖γ s - γ s'‖ * ‖res a (γ s') * res a (γ s)‖ ≤ ‖γ s - γ s'‖ * (1 / d * (1 / d)) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = (1 / d) ^ 2 * ‖γ s - γ s'‖ := by ring
  refine continuous_iff_continuousAt.mpr fun s ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s' ↦ hL s s') ?_
  have ht : Tendsto (fun s' ↦ (1 / d) ^ 2 * ‖γ s - γ s'‖) (𝓝 s)
      (𝓝 ((1 / d) ^ 2 * ‖γ s - γ s‖)) :=
    (((continuous_const.sub hγ).norm).const_mul ((1 / d) ^ 2)).tendsto s
  simpa using ht

/-- The spectrum of a self-adjoint element is real and bounded by the norm. -/
theorem spectrum_selfAdjoint {a : A} (ha : IsSelfAdjoint a) {t : ℂ} (ht : t ∈ spectrum ℂ a) :
    t.im = 0 ∧ |t.re| ≤ ‖a‖ := by
  have e := ha.mem_spectrum_eq_re ht
  refine ⟨by rw [e, Complex.ofReal_im], ?_⟩
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [spectrum.of_subsingleton a] at ht
    exact absurd ht (Set.notMem_empty t)
  · exact (Complex.abs_re_le_norm t).trans (spectrum.norm_le_norm_of_mem ht)

/-- Distance from a point with imaginary part `y` to the spectrum of a self-adjoint element. -/
theorem le_norm_sub_of_im {a : A} (ha : IsSelfAdjoint a) (x y : ℝ) {t : ℂ}
    (ht : t ∈ spectrum ℂ a) : |y| ≤ ‖(x : ℂ) + y * I - t‖ := by
  have h := Complex.abs_im_le_norm ((x : ℂ) + y * I - t)
  have e : ((x : ℂ) + y * I - t).im = y := by
    simp [(spectrum_selfAdjoint ha ht).1]
  rwa [e] at h

/-- Distance from a point with real part `x` to the spectrum of a self-adjoint element. -/
theorem le_norm_sub_of_re {a : A} (ha : IsSelfAdjoint a) (x y : ℝ) {t : ℂ}
    (ht : t ∈ spectrum ℂ a) : |x| - ‖a‖ ≤ ‖(x : ℂ) + y * I - t‖ := by
  have h := Complex.abs_re_le_norm ((x : ℂ) + y * I - t)
  have e : ((x : ℂ) + y * I - t).re = x - t.re := by simp
  rw [e] at h
  have h2 := (spectrum_selfAdjoint ha ht).2
  have h3 : |x| - |t.re| ≤ |x - t.re| := abs_sub_abs_le_abs_sub x t.re
  linarith

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]

/-- One side of the contour: the norm of the difference of the two integrals. -/
theorem norm_side_le (Φ : A →L[ℂ] B) (a₁ a₂ : A) [IsStarNormal a₁] [IsStarNormal a₂]
    (w γ : ℝ → ℂ) (hw : Continuous w) (hγ : Continuous γ) {d₁ d₂ : ℝ} (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) (h₁ : ∀ s, ∀ t ∈ spectrum ℂ a₁, d₁ ≤ ‖γ s - t‖)
    (h₂ : ∀ s, ∀ t ∈ spectrum ℂ a₂, d₂ ≤ ‖γ s - t‖) (lo hi : ℝ) (hle : lo ≤ hi) (g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume lo hi)
    (hb : ∀ s ∈ Ioc lo hi, ‖w s‖ * ‖Φ (res a₁ (γ s) - res a₂ (γ s))‖ ≤ g s) :
    ‖Φ (∫ s in lo..hi, w s • res a₁ (γ s)) - Φ (∫ s in lo..hi, w s • res a₂ (γ s))‖
      ≤ ∫ s in lo..hi, g s := by
  have i₁ : IntervalIntegrable (fun s ↦ w s • res a₁ (γ s)) volume lo hi :=
    (hw.smul (continuous_res_comp a₁ γ hγ hd₁ h₁)).intervalIntegrable _ _
  have i₂ : IntervalIntegrable (fun s ↦ w s • res a₂ (γ s)) volume lo hi :=
    (hw.smul (continuous_res_comp a₂ γ hγ hd₂ h₂)).intervalIntegrable _ _
  have e : Φ (∫ s in lo..hi, w s • res a₁ (γ s)) - Φ (∫ s in lo..hi, w s • res a₂ (γ s))
      = ∫ s in lo..hi, w s • Φ (res a₁ (γ s) - res a₂ (γ s)) := by
    rw [← map_sub, ← intervalIntegral.integral_sub i₁ i₂, ← Φ.intervalIntegral_comp_comm (i₁.sub i₂)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [map_sub, map_smul, smul_sub]
  rw [e]
  refine intervalIntegral.norm_integral_le_of_norm_le hle
    (Filter.Eventually.of_forall fun s hs ↦ ?_) hg
  rw [norm_smul]
  exact hb s hs

theorem integrable_comp_sub_left {ψ : ℝ → ℝ} (hψ : Integrable ψ) (E : ℝ) :
    Integrable fun x ↦ ψ (E - x) := by
  have h := (hψ.comp_neg).comp_sub_right E
  simpa only [neg_sub] using h

theorem integral_comp_sub_left_eq (ψ : ℝ → ℝ) (E : ℝ) : ∫ x, ψ (E - x) = ∫ x, ψ x := by
  have h := integral_sub_right_eq_self (fun u ↦ ψ (-u)) (μ := volume) E
  simp only [neg_sub] at h
  rw [h, integral_neg_eq_self ψ volume]

/-- The integral over a horizontal side of the bound of the integrand. -/
theorem integral_horizontal_bound {ε a : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (E : ℝ) {Gp Gm : ℝ}
    (hGp : 0 ≤ Gp) (hGm : 0 ≤ Gm) (lo hi : ℝ) (hle : lo ≤ hi) :
    IntervalIntegrable (fun x ↦ Real.exp (1 / 2) * (Gp * delta ε (E - x)
        + Gm * indicator {s : ℝ | a ≤ |s|} (delta ε) (E - x))) volume lo hi ∧
      ∫ x in lo..hi, Real.exp (1 / 2) * (Gp * delta ε (E - x)
        + Gm * indicator {s : ℝ | a ≤ |s|} (delta ε) (E - x))
        ≤ Real.exp (1 / 2) * (Gp + Gm * Real.exp (-(a ^ 2) / (2 * ε ^ 2))) := by
  have hmeas : MeasurableSet {s : ℝ | a ≤ |s|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have i1 : Integrable fun x ↦ delta ε (E - x) := integrable_comp_sub_left (integrable_delta hε) E
  have i2 : Integrable fun x ↦ indicator {s : ℝ | a ≤ |s|} (delta ε) (E - x) :=
    integrable_comp_sub_left ((integrable_delta hε).indicator hmeas) E
  have i3 : Integrable fun x ↦ Real.exp (1 / 2) * (Gp * delta ε (E - x)
      + Gm * indicator {s : ℝ | a ≤ |s|} (delta ε) (E - x)) :=
    ((i1.const_mul Gp).add (i2.const_mul Gm)).const_mul _
  have hnn : ∀ x, 0 ≤ Real.exp (1 / 2) * (Gp * delta ε (E - x)
      + Gm * indicator {s : ℝ | a ≤ |s|} (delta ε) (E - x)) := fun x ↦
    mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg hGp (delta_nonneg hε _))
      (mul_nonneg hGm (indicator_nonneg (fun s _ ↦ delta_nonneg hε s) _)))
  refine ⟨i3.intervalIntegrable, ?_⟩
  rw [intervalIntegral.integral_of_le hle]
  refine (setIntegral_le_integral i3 (Filter.Eventually.of_forall hnn)).trans ?_
  rw [integral_const_mul, integral_add (i1.const_mul Gp) (i2.const_mul Gm), integral_const_mul,
    integral_const_mul, integral_comp_sub_left_eq (delta ε) E,
    integral_comp_sub_left_eq (indicator {s : ℝ | a ≤ |s|} (delta ε)) E, integral_delta hε, mul_one]
  have ht := integral_indicator_delta_le hε ha
  have h2 := mul_le_mul_of_nonneg_left ht hGm
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

/-- **Step 5, the contour bound.** -/
theorem contour_bound (Φ : A →L[ℂ] B) {a₁ a₂ : A} (h₁ : IsSelfAdjoint a₁)
    (h₂ : IsSelfAdjoint a₂) {ε a E L Gp Gm Gv : ℝ} (hε : 0 < ε) (ha : 0 ≤ a)
    (hL₁ : ‖a₁‖ < L) (hL₂ : ‖a₂‖ < L) (hGp : 0 ≤ Gp)
    (hplus : ∀ t y : ℝ, |y| = ε → |E - t| < a →
      ‖Φ (res a₁ (t + y * I) - res a₂ (t + y * I))‖ ≤ Gp)
    (hminus : ∀ t y : ℝ, |y| = ε → ‖Φ (res a₁ (t + y * I) - res a₂ (t + y * I))‖ ≤ Gm)
    (hvert : ∀ t y : ℝ, |t| = L → |y| ≤ ε →
      ‖Φ (res a₁ (t + y * I) - res a₂ (t + y * I))‖ ≤ Gv) :
    2 * Real.pi * ‖Φ (cfc (gaussC ε E) a₁ - cfc (gaussC ε E) a₂)‖
      ≤ 2 * Real.exp (1 / 2) * (Gp + Gm * Real.exp (-(a ^ 2) / (2 * ε ^ 2)))
        + 2 * ε * Real.exp (1 / 2) * Gv * (delta ε (E - L) + delta ε (E + L)) := by
  have := h₁.isStarNormal
  have := h₂.isStarNormal
  have hLpos : 0 < L := (norm_nonneg a₁).trans_lt hL₁
  have hGm : 0 ≤ Gm := (norm_nonneg _).trans (hminus 0 ε (abs_of_pos hε))
  have hf := differentiable_gaussC ε E
  have hfc := hf.continuous
  -- the spectra are inside the rectangle
  have hs : ∀ {b : A}, IsSelfAdjoint b → ‖b‖ < L → ∀ t ∈ spectrum ℂ b,
      -L < t.re ∧ t.re < L ∧ -ε < t.im ∧ t.im < ε := by
    intro b hb hbL t ht
    obtain ⟨him, hre⟩ := spectrum_selfAdjoint hb ht
    have h' := abs_lt.mp (hre.trans_lt hbL)
    exact ⟨h'.1, h'.2, by rw [him]; linarith, by rw [him]; exact hε⟩
  have E1 := cfc_eq_rect a₁ (gaussC ε E) hf (-L) L (-ε) ε (by linarith) (by linarith)
    (hs h₁ hL₁)
  have E2 := cfc_eq_rect a₂ (gaussC ε E) hf (-L) L (-ε) ε (by linarith) (by linarith)
    (hs h₂ hL₂)
  -- distances from the sides to the spectra
  have dh : ∀ {b : A}, IsSelfAdjoint b → ∀ y : ℝ, |y| = ε → ∀ s : ℝ, ∀ t ∈ spectrum ℂ b,
      ε ≤ ‖(s : ℂ) + y * I - t‖ := fun hb y hy s t ht ↦ hy ▸ le_norm_sub_of_im hb s y ht
  have dv : ∀ {b : A}, IsSelfAdjoint b → ∀ x : ℝ, |x| = L → ∀ s : ℝ, ∀ t ∈ spectrum ℂ b,
      L - ‖b‖ ≤ ‖(x : ℂ) + s * I - t‖ := fun hb x hx s t ht ↦ hx ▸ le_norm_sub_of_re hb x s ht
  have hεn : |(-ε : ℝ)| = ε := by rw [abs_neg, abs_of_pos hε]
  have hεp : |ε| = ε := abs_of_pos hε
  have hLn : |(-L : ℝ)| = L := by rw [abs_neg, abs_of_pos hLpos]
  have hLp : |L| = L := abs_of_pos hLpos
  -- the horizontal sides
  obtain ⟨gi, gle⟩ := integral_horizontal_bound hε ha E hGp hGm (-L) L (by linarith)
  have hor : ∀ y : ℝ, |y| = ε →
      ‖Φ (∫ x in (-L)..L, gaussC ε E (x + y * I) • res a₁ (x + y * I))
        - Φ (∫ x in (-L)..L, gaussC ε E (x + y * I) • res a₂ (x + y * I))‖
        ≤ Real.exp (1 / 2) * (Gp + Gm * Real.exp (-(a ^ 2) / (2 * ε ^ 2))) := by
    intro y hy
    refine (norm_side_le Φ a₁ a₂ (fun x : ℝ ↦ gaussC ε E (x + y * I))
      (fun x : ℝ ↦ (x : ℂ) + y * I) (by fun_prop) (by fun_prop) hε hε (dh h₁ y hy) (dh h₂ y hy)
      (-L) L (by linarith) _ gi fun x _ ↦ ?_).trans gle
    have hfx := norm_gaussC_le hε E x hy.le
    have hδ := delta_nonneg hε (E - x)
    calc ‖gaussC ε E (x + y * I)‖ * ‖Φ (res a₁ (x + y * I) - res a₂ (x + y * I))‖
        ≤ Real.exp (1 / 2) * delta ε (E - x)
            * ‖Φ (res a₁ (x + y * I) - res a₂ (x + y * I))‖ :=
          mul_le_mul_of_nonneg_right hfx (norm_nonneg _)
      _ = Real.exp (1 / 2)
            * (delta ε (E - x) * ‖Φ (res a₁ (x + y * I) - res a₂ (x + y * I))‖) := by ring
      _ ≤ Real.exp (1 / 2) * (Gp * delta ε (E - x)
            + Gm * indicator {s : ℝ | a ≤ |s|} (delta ε) (E - x)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          by_cases hc : a ≤ |E - x|
          · rw [indicator_of_mem (by exact hc)]
            have := mul_le_mul_of_nonneg_left (hminus x y hy) hδ
            nlinarith [mul_nonneg hGp hδ]
          · rw [indicator_of_notMem (by exact hc), mul_zero, add_zero]
            have := mul_le_mul_of_nonneg_left (hplus x y hy (not_le.mp hc)) hδ
            linarith
  -- the vertical sides
  have ver : ∀ x : ℝ, |x| = L →
      ‖Φ (∫ y in (-ε)..ε, gaussC ε E (x + y * I) • res a₁ (x + y * I))
        - Φ (∫ y in (-ε)..ε, gaussC ε E (x + y * I) • res a₂ (x + y * I))‖
        ≤ 2 * ε * (Real.exp (1 / 2) * delta ε (E - x) * Gv) := by
    intro x hx
    refine (norm_side_le Φ a₁ a₂ (fun y : ℝ ↦ gaussC ε E (x + y * I))
      (fun y : ℝ ↦ (x : ℂ) + y * I) (by fun_prop) (by fun_prop) (sub_pos.mpr hL₁)
      (sub_pos.mpr hL₂) (dv h₁ x hx) (dv h₂ x hx) (-ε) ε (by linarith)
      (fun _ ↦ Real.exp (1 / 2) * delta ε (E - x) * Gv) intervalIntegrable_const
      fun y hy ↦ ?_).trans ?_
    · have hy' : |y| ≤ ε := abs_le.mpr ⟨hy.1.le, hy.2⟩
      exact mul_le_mul (norm_gaussC_le hε E x hy') (hvert x y hx hy') (norm_nonneg _)
        (mul_nonneg (Real.exp_pos _).le (delta_nonneg hε _))
    · rw [intervalIntegral.integral_const, smul_eq_mul]
      apply le_of_eq
      ring
  have H1 := hor (-ε) hεn
  have H2 := hor ε hεp
  have H3 := ver L hLp
  have H4 := ver (-L) hLn
  rw [sub_neg_eq_add] at H4
  -- assembly
  have key : (2 * Real.pi * I) • Φ (cfc (gaussC ε E) a₁ - cfc (gaussC ε E) a₂)
      = (Φ (∫ x in (-L)..L, gaussC ε E (x + (-ε : ℝ) * I) • res a₁ (x + (-ε : ℝ) * I))
          - Φ (∫ x in (-L)..L, gaussC ε E (x + (-ε : ℝ) * I) • res a₂ (x + (-ε : ℝ) * I)))
        - (Φ (∫ x in (-L)..L, gaussC ε E (x + ε * I) • res a₁ (x + ε * I))
          - Φ (∫ x in (-L)..L, gaussC ε E (x + ε * I) • res a₂ (x + ε * I)))
        + I • (Φ (∫ y in (-ε)..ε, gaussC ε E (L + y * I) • res a₁ (L + y * I))
          - Φ (∫ y in (-ε)..ε, gaussC ε E (L + y * I) • res a₂ (L + y * I)))
        - I • (Φ (∫ y in (-ε)..ε, gaussC ε E ((-L : ℝ) + y * I) • res a₁ ((-L : ℝ) + y * I))
          - Φ (∫ y in (-ε)..ε, gaussC ε E ((-L : ℝ) + y * I) • res a₂ ((-L : ℝ) + y * I))) := by
    rw [← map_smul, smul_sub, E1, E2]
    simp only [map_sub, map_add, map_smul, smul_sub]
    abel
  have hn : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  have hnorm := congrArg norm key
  rw [norm_smul, hn] at hnorm
  rw [hnorm]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul]
  have : (2 : ℝ) * Real.exp (1 / 2) * (Gp + Gm * Real.exp (-(a ^ 2) / (2 * ε ^ 2)))
      + 2 * ε * Real.exp (1 / 2) * Gv * (delta ε (E - L) + delta ε (E + L))
      = Real.exp (1 / 2) * (Gp + Gm * Real.exp (-(a ^ 2) / (2 * ε ^ 2)))
        + Real.exp (1 / 2) * (Gp + Gm * Real.exp (-(a ^ 2) / (2 * ε ^ 2)))
        + 2 * ε * (Real.exp (1 / 2) * delta ε (E - L) * Gv)
        + 2 * ε * (Real.exp (1 / 2) * delta ε (E + L) * Gv) := by ring
  rw [this]
  exact add_le_add (add_le_add (add_le_add H1 H2) H3) H4

end WTruncation
