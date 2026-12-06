import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Shifting the line of integration of an entire function

* `integral_eq_integral_add_mul_I`: if `F` is entire and `‖F(x + iy)‖ ≤ C e^{-a x²}` for all
  real `x` and all `y` between `0` and `c`, then `∫_ℝ F(x) dx = ∫_ℝ F(x + ic) dx`
  (Cauchy's theorem on rectangles, the vertical sides tend to zero).
-/

namespace DosProofs

open Complex MeasureTheory Filter Topology Set intervalIntegral

theorem tendsto_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Tendsto (fun R : ℝ ↦ Real.exp (-a * R ^ 2)) atTop (𝓝 0) := by
  have h : Tendsto (fun R : ℝ ↦ -a * R ^ 2) atTop atBot := by
    have h2 : Tendsto (fun R : ℝ ↦ a * R ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop ha
    exact (tendsto_neg_atTop_atBot.comp h2).congr fun R ↦ by simp [neg_mul]
  exact Real.tendsto_exp_atBot.comp h

theorem integrable_of_gauss_bound {f : ℝ → ℂ} (hf : Continuous f) {a C : ℝ} (ha : 0 < a)
    (hb : ∀ x, ‖f x‖ ≤ C * Real.exp (-a * x ^ 2)) : Integrable f :=
  Integrable.mono' ((integrable_exp_neg_mul_sq ha).const_mul C) hf.aestronglyMeasurable
    (Eventually.of_forall hb)

/-- **Shift of the line of integration.** -/
theorem integral_eq_integral_add_mul_I {F : ℂ → ℂ} (hF : Differentiable ℂ F) (c : ℝ) {a C : ℝ}
    (ha : 0 < a) (hb : ∀ x y : ℝ, y ∈ uIcc 0 c → ‖F (x + y * I)‖ ≤ C * Real.exp (-a * x ^ 2)) :
    ∫ x : ℝ, F x = ∫ x : ℝ, F (x + c * I) := by
  have hcont : ∀ y : ℝ, Continuous fun x : ℝ ↦ F (x + y * I) := fun y ↦
    hF.continuous.comp (continuous_ofReal.add continuous_const)
  have h0 : ∀ x : ℝ, F (x + (0 : ℝ) * I) = F x := fun x ↦ by simp
  have hi0 : Integrable fun x : ℝ ↦ F x := by
    refine integrable_of_gauss_bound (C := C) (hF.continuous.comp continuous_ofReal) ha
      fun x ↦ ?_
    rw [← h0 x]; exact hb x 0 left_mem_uIcc
  have hic : Integrable fun x : ℝ ↦ F (x + c * I) :=
    integrable_of_gauss_bound (hcont c) ha fun x ↦ hb x c right_mem_uIcc
  -- the difference of the integrals over `[-R, R]`
  set Dif : ℝ → ℂ := fun R ↦ (∫ x in (-R)..R, F x) - ∫ x in (-R)..R, F (x + c * I) with hD
  have hlim : Tendsto Dif atTop (𝓝 ((∫ x : ℝ, F x) - ∫ x : ℝ, F (x + c * I))) :=
    (intervalIntegral_tendsto_integral hi0 tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral hic tendsto_neg_atTop_atBot tendsto_id)
  have hvert : ∀ R : ℝ, ∀ s : ℝ, s = R ∨ s = -R →
      ‖∫ y in (0 : ℝ)..c, F (s + y * I)‖ ≤ C * Real.exp (-a * R ^ 2) * |c - 0| := by
    intro R s hs
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
    have := hb s y (uIoc_subset_uIcc hy)
    rcases hs with rfl | rfl
    · exact this
    · simpa using this
  have hbound : ∀ R : ℝ, ‖Dif R‖ ≤ 2 * (C * Real.exp (-a * R ^ 2) * |c|) := by
    intro R
    have hrect := integral_boundary_rect_eq_zero_of_differentiableOn F (⟨-R, 0⟩ : ℂ) ⟨R, c⟩
      hF.differentiableOn
    simp only at hrect
    have hDR : Dif R = I • (∫ y in (0 : ℝ)..c, F ((-R : ℝ) + y * I))
        - I • (∫ y in (0 : ℝ)..c, F (R + y * I)) := by
      rw [hD]
      simp only [h0] at hrect
      have e : ((-R : ℝ) : ℂ) = -(R : ℂ) := by push_cast; ring
      simp only [ofReal_neg] at hrect ⊢
      linear_combination hrect
    rw [hDR]
    have h1 := hvert R (-R) (Or.inr rfl)
    have h2 := hvert R R (Or.inl rfl)
    rw [sub_zero] at h1 h2
    calc ‖I • (∫ y in (0 : ℝ)..c, F ((-R : ℝ) + y * I)) - I • ∫ y in (0 : ℝ)..c, F (R + y * I)‖
        ≤ ‖I • (∫ y in (0 : ℝ)..c, F ((-R : ℝ) + y * I))‖
          + ‖I • ∫ y in (0 : ℝ)..c, F (R + y * I)‖ := norm_sub_le _ _
      _ = ‖∫ y in (0 : ℝ)..c, F ((-R : ℝ) + y * I)‖ + ‖∫ y in (0 : ℝ)..c, F (R + y * I)‖ := by
          rw [norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul]
      _ ≤ 2 * (C * Real.exp (-a * R ^ 2) * |c|) := by linarith
  have hzero : Tendsto Dif atTop (𝓝 0) := by
    refine squeeze_zero_norm hbound ?_
    have := ((tendsto_exp_neg_mul_sq ha).const_mul C).mul_const |c| |>.const_mul 2
    simpa using this
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim hzero)

/-- A function of two complex variables, holomorphic in each variable, continuous, with a
Gaussian bound `C_R e^{-a(x₁² + x₂²)}` on the products of the strips `|Im z_i| ≤ R`. -/
structure GaussEntire (G : ℂ → ℂ → ℂ) : Prop where
  hol₁ : ∀ z₂, Differentiable ℂ fun z₁ ↦ G z₁ z₂
  hol₂ : ∀ z₁, Differentiable ℂ fun z₂ ↦ G z₁ z₂
  cont : Continuous fun p : ℂ × ℂ ↦ G p.1 p.2
  bound : ∃ a : ℝ, 0 < a ∧ ∀ R : ℝ, ∃ C : ℝ, ∀ x₁ x₂ y₁ y₂ : ℝ, |y₁| ≤ R → |y₂| ≤ R →
    ‖G (x₁ + y₁ * I) (x₂ + y₂ * I)‖ ≤ C * Real.exp (-a * (x₁ ^ 2 + x₂ ^ 2))

theorem GaussEntire.continuous_shift {G : ℂ → ℂ → ℂ} (hG : GaussEntire G) (y₁ y₂ : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ G (p.1 + y₁ * I) (p.2 + y₂ * I) :=
  hG.cont.comp ((((continuous_ofReal.comp continuous_fst).add continuous_const)).prodMk
    ((continuous_ofReal.comp continuous_snd).add continuous_const))

theorem GaussEntire.integrable_shift {G : ℂ → ℂ → ℂ} (hG : GaussEntire G) {a : ℝ} (ha : 0 < a)
    {R C : ℝ} (hC : ∀ x₁ x₂ y₁ y₂ : ℝ, |y₁| ≤ R → |y₂| ≤ R →
      ‖G (x₁ + y₁ * I) (x₂ + y₂ * I)‖ ≤ C * Real.exp (-a * (x₁ ^ 2 + x₂ ^ 2)))
    {y₁ y₂ : ℝ} (h₁ : |y₁| ≤ R) (h₂ : |y₂| ≤ R) :
    Integrable fun p : ℝ × ℝ ↦ G (p.1 + y₁ * I) (p.2 + y₂ * I) := by
  have hg : Integrable fun p : ℝ × ℝ ↦
      (C * Real.exp (-a * p.1 ^ 2)) * Real.exp (-a * p.2 ^ 2) :=
    ((integrable_exp_neg_mul_sq ha).const_mul C).mul_prod (integrable_exp_neg_mul_sq ha)
  refine Integrable.mono' hg (hG.continuous_shift y₁ y₂).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  have e : C * Real.exp (-a * p.1 ^ 2) * Real.exp (-a * p.2 ^ 2)
      = C * Real.exp (-a * (p.1 ^ 2 + p.2 ^ 2)) := by
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  rw [e]
  exact hC p.1 p.2 y₁ y₂ h₁ h₂

theorem abs_le_of_mem_uIcc {y c : ℝ} (hy : y ∈ uIcc 0 c) : |y| ≤ |c| := by
  rcases le_total 0 c with h | h
  · rw [uIcc_of_le h] at hy
    rw [abs_of_nonneg hy.1, abs_of_nonneg h]; exact hy.2
  · rw [uIcc_of_ge h] at hy
    rw [abs_of_nonpos hy.2, abs_of_nonpos h]; linarith [hy.1]

/-- **Shift of the plane of integration** (Cauchy's theorem in each of the two variables). -/
theorem GaussEntire.integral_shift {G : ℂ → ℂ → ℂ} (hG : GaussEntire G) (y₁ y₂ : ℝ) :
    ∫ p : ℝ × ℝ, G p.1 p.2 = ∫ p : ℝ × ℝ, G (p.1 + y₁ * I) (p.2 + y₂ * I) := by
  obtain ⟨a, ha, hbd⟩ := hG.bound
  obtain ⟨C, hC⟩ := hbd (max |y₁| |y₂|)
  have hR1 : |y₁| ≤ max |y₁| |y₂| := le_max_left _ _
  have hR2 : |y₂| ≤ max |y₁| |y₂| := le_max_right _ _
  have h0 : (0 : ℝ) ≤ max |y₁| |y₂| := (abs_nonneg _).trans hR1
  have hz : ∀ x : ℝ, ((x : ℂ) + ((0 : ℝ) : ℂ) * I) = x := fun x ↦ by simp
  have hint : ∀ s₁ s₂ : ℝ, |s₁| ≤ max |y₁| |y₂| → |s₂| ≤ max |y₁| |y₂| →
      Integrable fun p : ℝ × ℝ ↦ G (p.1 + s₁ * I) (p.2 + s₂ * I) :=
    fun s₁ s₂ h₁ h₂ ↦ hG.integrable_shift ha hC h₁ h₂
  have i00 := hint 0 0 (by simp [h0]) (by simp [h0])
  have i02 := hint 0 y₂ (by simp [h0]) hR2
  have i12 := hint y₁ y₂ hR1 hR2
  simp only [hz] at i00 i02
  rw [Measure.volume_eq_prod] at i00 i02 i12
  -- first step: shift in the second variable
  have step1 : ∫ p : ℝ × ℝ, G p.1 p.2 = ∫ p : ℝ × ℝ, G p.1 (p.2 + y₂ * I) := by
    rw [Measure.volume_eq_prod, integral_prod _ i00, integral_prod _ i02]
    refine integral_congr_ae (Eventually.of_forall fun x₁ ↦ ?_)
    refine integral_eq_integral_add_mul_I (hG.hol₂ x₁) y₂ (C := C * Real.exp (-a * x₁ ^ 2)) ha
      fun x₂ y hy ↦ ?_
    have := hC x₁ x₂ 0 y (by simp [h0]) ((abs_le_of_mem_uIcc hy).trans hR2)
    rw [hz] at this
    calc ‖G x₁ (x₂ + y * I)‖ ≤ C * Real.exp (-a * (x₁ ^ 2 + x₂ ^ 2)) := this
      _ = C * Real.exp (-a * x₁ ^ 2) * Real.exp (-a * x₂ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
  -- second step: shift in the first variable
  have step2 : ∫ p : ℝ × ℝ, G p.1 (p.2 + y₂ * I)
      = ∫ p : ℝ × ℝ, G (p.1 + y₁ * I) (p.2 + y₂ * I) := by
    rw [Measure.volume_eq_prod, integral_prod_symm _ i02, integral_prod_symm _ i12]
    refine integral_congr_ae (Eventually.of_forall fun x₂ ↦ ?_)
    refine integral_eq_integral_add_mul_I (hG.hol₁ (x₂ + y₂ * I)) y₁
      (C := C * Real.exp (-a * x₂ ^ 2)) ha fun x₁ y hy ↦ ?_
    have := hC x₁ x₂ y y₂ ((abs_le_of_mem_uIcc hy).trans hR1) hR2
    calc ‖G (x₁ + y * I) (x₂ + y₂ * I)‖ ≤ C * Real.exp (-a * (x₁ ^ 2 + x₂ ^ 2)) := this
      _ = C * Real.exp (-a * x₂ ^ 2) * Real.exp (-a * x₁ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
  rw [step1, step2]

/-- The integrand of the Fourier transform at `ξ`, extended to complex arguments. -/
noncomputable def fourierKer (G : ℂ → ℂ → ℂ) (ξ : ℂ) (z₁ z₂ : ℂ) : ℂ :=
  G z₁ z₂ * exp (-(I * ((ξ.re : ℂ) * z₁ + (ξ.im : ℂ) * z₂)))

theorem norm_exp_fourier (ξ : ℂ) (x₁ x₂ y₁ y₂ : ℝ) :
    ‖exp (-(I * ((ξ.re : ℂ) * (x₁ + y₁ * I) + (ξ.im : ℂ) * (x₂ + y₂ * I))))‖
      = Real.exp (ξ.re * y₁ + ξ.im * y₂) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [neg_re, mul_re, I_re, I_im, add_re, add_im, mul_im, ofReal_re, ofReal_im]
  ring

theorem GaussEntire.fourierKer_gauss {G : ℂ → ℂ → ℂ} (hG : GaussEntire G) (ξ : ℂ) :
    GaussEntire (fourierKer G ξ) := by
  obtain ⟨a, ha, hbd⟩ := hG.bound
  refine ⟨fun z₂ ↦ ?_, fun z₁ ↦ ?_, ?_, ⟨a, ha, fun R ↦ ?_⟩⟩
  · exact (hG.hol₁ z₂).mul (by fun_prop)
  · exact (hG.hol₂ z₁).mul (by fun_prop)
  · unfold DosProofs.fourierKer
    exact hG.cont.mul (by fun_prop)
  · obtain ⟨C, hC⟩ := hbd R
    refine ⟨C * Real.exp ((|ξ.re| + |ξ.im|) * R), fun x₁ x₂ y₁ y₂ h₁ h₂ ↦ ?_⟩
    unfold DosProofs.fourierKer
    rw [norm_mul, norm_exp_fourier]
    have hC0 : 0 ≤ C := (norm_nonneg _).trans ((hC 0 0 0 0 (by
      have := (abs_nonneg y₁).trans h₁; simpa using this) (by
      have := (abs_nonneg y₁).trans h₁; simpa using this)).trans (by
        simp))
    have he : Real.exp (ξ.re * y₁ + ξ.im * y₂) ≤ Real.exp ((|ξ.re| + |ξ.im|) * R) := by
      rw [Real.exp_le_exp]
      have e1 : ξ.re * y₁ ≤ |ξ.re| * R :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
      have e2 : ξ.im * y₂ ≤ |ξ.im| * R :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
      linarith
    calc ‖G (x₁ + y₁ * I) (x₂ + y₂ * I)‖ * Real.exp (ξ.re * y₁ + ξ.im * y₂)
        ≤ C * Real.exp (-a * (x₁ ^ 2 + x₂ ^ 2)) * Real.exp ((|ξ.re| + |ξ.im|) * R) :=
          mul_le_mul (hC x₁ x₂ y₁ y₂ h₁ h₂) he (Real.exp_pos _).le
            (mul_nonneg hC0 (Real.exp_pos _).le)
      _ = C * Real.exp ((|ξ.re| + |ξ.im|) * R) * Real.exp (-a * (x₁ ^ 2 + x₂ ^ 2)) := by ring

/-- **Exponential decay of the Fourier transform.** If `G` is `GaussEntire`, then for every
`t ≥ 0` there is `C` with `|∫_{ℝ²} G(x) e^{-iξ·x} dx| ≤ C e^{-t‖ξ‖}` for all `ξ`. -/
theorem GaussEntire.fourier_decay {G : ℂ → ℂ → ℂ} (hG : GaussEntire G) {t : ℝ} (ht : 0 ≤ t) :
    ∃ C : ℝ, ∀ ξ : ℂ, ‖∫ p : ℝ × ℝ, fourierKer G ξ p.1 p.2‖ ≤ C * Real.exp (-(t * ‖ξ‖)) := by
  obtain ⟨a, ha, hbd⟩ := hG.bound
  obtain ⟨C, hC⟩ := hbd t
  have hg : Integrable fun p : ℝ × ℝ ↦ C * Real.exp (-a * (p.1 ^ 2 + p.2 ^ 2)) := by
    have h := ((integrable_exp_neg_mul_sq ha).const_mul C).mul_prod (integrable_exp_neg_mul_sq ha)
    refine h.congr (Eventually.of_forall fun p ↦ ?_)
    simp only
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  refine ⟨∫ p : ℝ × ℝ, C * Real.exp (-a * (p.1 ^ 2 + p.2 ^ 2)), fun ξ ↦ ?_⟩
  -- the shift `y = -t ξ / ‖ξ‖`
  obtain ⟨y₁, y₂, hy₁, hy₂, hdot⟩ : ∃ y₁ y₂ : ℝ, |y₁| ≤ t ∧ |y₂| ≤ t ∧
      ξ.re * y₁ + ξ.im * y₂ = -(t * ‖ξ‖) := by
    by_cases h0 : ξ = 0
    · refine ⟨0, 0, by simp [ht], by simp [ht], by simp [h0]⟩
    · have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr h0
      refine ⟨-t * ξ.re / ‖ξ‖, -t * ξ.im / ‖ξ‖, ?_, ?_, ?_⟩
      · rw [abs_div, abs_mul, abs_neg, abs_of_nonneg ht, abs_of_pos hn, mul_div_assoc]
        exact mul_le_of_le_one_right ht ((div_le_one hn).mpr (Complex.abs_re_le_norm ξ))
      · rw [abs_div, abs_mul, abs_neg, abs_of_nonneg ht, abs_of_pos hn, mul_div_assoc]
        exact mul_le_of_le_one_right ht ((div_le_one hn).mpr (Complex.abs_im_le_norm ξ))
      · have hsq : ξ.re ^ 2 + ξ.im ^ 2 = ‖ξ‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        field_simp
        nlinarith [hsq]
  rw [(hG.fourierKer_gauss ξ).integral_shift y₁ y₂, ← MeasureTheory.integral_mul_const]
  refine norm_integral_le_of_norm_le (hg.mul_const _) (Eventually.of_forall fun p ↦ ?_)
  unfold DosProofs.fourierKer
  rw [norm_mul, norm_exp_fourier, hdot]
  exact mul_le_mul_of_nonneg_right (hC p.1 p.2 y₁ y₂ hy₁ hy₂) (Real.exp_pos _).le

end DosProofs
