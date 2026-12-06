import DosProofs.Refit
import DosProofs.FKDecay
import DosProofs.AnalyticModel

/-!
# The refitted transforms extend to a complex strip (hypothesis `TBData.Ext` of Lemma S2.7)

For the refitted interlayer hopping functions `h̃`, the transform
`ĥ(ξ + iζ) = (4π²)⁻¹ ∫ h̃(x) e^{-iξ·x} e^{ζ·x} dx` is defined for all `ξ, ζ ∈ ℝ²`, is holomorphic
along complex lines, and satisfies `|ĥ(ξ + iζ)| ≤ C e^{-γ_c ‖ξ‖}` for `‖ζ‖ < γ₀`, for any
`γ₀ > 0` and `γ_c ≥ 0`. Hence the refitted model satisfies `TBData.Ext` (`RefitParams.ext`), the
hypothesis under which Lemma S2.7 is verified.
-/

namespace DosProofs

open Complex MeasureTheory Filter Topology

/-- `GaussEntire.fourier_decay` with an explicit constant that depends only on the bound. -/
theorem GaussEntire.fourier_decay_of {G : ℂ → ℂ → ℂ} (hG : GaussEntire G) {a t C : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t) (hC : ∀ x₁ x₂ y₁ y₂ : ℝ, |y₁| ≤ t → |y₂| ≤ t →
      ‖G (x₁ + y₁ * I) (x₂ + y₂ * I)‖ ≤ C * Real.exp (-a * (x₁ ^ 2 + x₂ ^ 2))) (ξ : ℂ) :
    ‖∫ p : ℝ × ℝ, fourierKer G ξ p.1 p.2‖ ≤
      (∫ p : ℝ × ℝ, C * Real.exp (-a * (p.1 ^ 2 + p.2 ^ 2))) * Real.exp (-(t * ‖ξ‖)) := by
  have hg : Integrable fun p : ℝ × ℝ ↦ C * Real.exp (-a * (p.1 ^ 2 + p.2 ^ 2)) := by
    have h := ((integrable_exp_neg_mul_sq ha).const_mul C).mul_prod (integrable_exp_neg_mul_sq ha)
    refine h.congr (Eventually.of_forall fun p ↦ ?_)
    simp only
    rw [mul_assoc, ← Real.exp_add]; ring_nf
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

theorem lin_le_sq (a : ℝ) (ha : 0 < a) (ζ : ℂ) (x₁ x₂ : ℝ) :
    ζ.re * x₁ + ζ.im * x₂ ≤ ‖ζ‖ ^ 2 / (2 * a) + a / 2 * (x₁ ^ 2 + x₂ ^ 2) := by
  have hsq : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hsq, div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a * x₁ - ζ.re), sq_nonneg (a * x₂ - ζ.im)]

/-- `G(z) e^{ζ·z}`, the entire extension of `h̃(x) e^{ζ·x}`. -/
noncomputable def RefitParams.Gz (P : RefitParams) (u u' ζ : ℂ) (z₁ z₂ : ℂ) : ℂ :=
  P.G u u' z₁ z₂ * exp ((ζ.re : ℂ) * z₁ + (ζ.im : ℂ) * z₂)

theorem norm_exp_lin (ζ : ℂ) (x₁ x₂ y₁ y₂ : ℝ) :
    ‖exp ((ζ.re : ℂ) * (x₁ + y₁ * I) + (ζ.im : ℂ) * (x₂ + y₂ * I))‖ =
      Real.exp (ζ.re * x₁ + ζ.im * x₂) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, add_im, mul_im]
  ring

theorem RefitParams.Gz_bound (P : RefitParams) (u u' : ℂ) {a R C Z : ℝ} (ha : 0 < a)
    (hC : ∀ x₁ x₂ y₁ y₂ : ℝ, |y₁| ≤ R → |y₂| ≤ R →
      ‖P.G u u' (x₁ + y₁ * I) (x₂ + y₂ * I)‖ ≤ C * Real.exp (-a * (x₁ ^ 2 + x₂ ^ 2)))
    (hR : 0 ≤ R) {ζ : ℂ} (hZ : ‖ζ‖ ≤ Z) (x₁ x₂ y₁ y₂ : ℝ) (h₁ : |y₁| ≤ R) (h₂ : |y₂| ≤ R) :
    ‖P.Gz u u' ζ (x₁ + y₁ * I) (x₂ + y₂ * I)‖ ≤
      C * Real.exp (Z ^ 2 / (2 * a)) * Real.exp (-(a / 2) * (x₁ ^ 2 + x₂ ^ 2)) := by
  have hC0 : 0 ≤ C := by
    have h := hC 0 0 0 0 (by simpa using hR) (by simpa using hR)
    have := (norm_nonneg _).trans h
    simpa using this
  unfold RefitParams.Gz
  rw [norm_mul, norm_exp_lin]
  have hl := lin_le_sq a ha ζ x₁ x₂
  have hz : ‖ζ‖ ^ 2 / (2 * a) ≤ Z ^ 2 / (2 * a) := by
    gcongr
  calc ‖P.G u u' (x₁ + y₁ * I) (x₂ + y₂ * I)‖ * Real.exp (ζ.re * x₁ + ζ.im * x₂)
      ≤ C * Real.exp (-a * (x₁ ^ 2 + x₂ ^ 2)) *
          Real.exp (Z ^ 2 / (2 * a) + a / 2 * (x₁ ^ 2 + x₂ ^ 2)) :=
        mul_le_mul (hC x₁ x₂ y₁ y₂ h₁ h₂) (Real.exp_le_exp.mpr (by linarith))
          (Real.exp_pos _).le (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; ring_nf

theorem RefitParams.gaussEntire_Gz (P : RefitParams) (u u' ζ : ℂ) :
    GaussEntire (P.Gz u u' ζ) := by
  have hG := P.gaussEntire u u'
  obtain ⟨a, ha, hbd⟩ := hG.bound
  refine ⟨fun z₂ ↦ ?_, fun z₁ ↦ ?_, ?_, ⟨a / 2, by positivity, fun R ↦ ?_⟩⟩
  · exact (hG.hol₁ z₂).mul (by fun_prop)
  · exact (hG.hol₂ z₁).mul (by fun_prop)
  · unfold RefitParams.Gz
    exact hG.cont.mul (by fun_prop)
  · obtain ⟨C, hC⟩ := hbd |R|
    refine ⟨C * Real.exp (‖ζ‖ ^ 2 / (2 * a)), fun x₁ x₂ y₁ y₂ h₁ h₂ ↦ ?_⟩
    exact P.Gz_bound u u' ha hC (abs_nonneg R) le_rfl x₁ x₂ y₁ y₂ (h₁.trans (le_abs_self R))
      (h₂.trans (le_abs_self R))

/-- The transform of `h̃` at the complex momentum `ξ + iζ`,
`ĥ(ξ + iζ) = (4π²)⁻¹ ∫ h̃(x) e^{-iξ·x} e^{ζ·x} dx`. -/
noncomputable def RefitParams.hE (P : RefitParams) (u u' ξ ζ : ℂ) : ℂ :=
  (1 / (4 * (Real.pi : ℂ) ^ 2)) *
    ∫ x, P.h u u' x * exp (-(I * (dot ξ x : ℝ))) * exp ((dot ζ x : ℝ))

theorem RefitParams.hE_zero (P : RefitParams) (u u' ξ : ℂ) :
    P.hE u u' ξ 0 = (1 / (4 * (Real.pi : ℂ) ^ 2)) *
      ∫ x, P.h u u' x * exp (-(I * (dot ξ x : ℝ))) := by
  unfold RefitParams.hE
  congr 2; funext x
  simp [dot]

theorem RefitParams.hE_eq_prod (P : RefitParams) {u u' : ℂ} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (ξ ζ : ℂ) : ∫ x, P.h u u' x * exp (-(I * (dot ξ x : ℝ))) * exp ((dot ζ x : ℝ)) =
      ∫ p : ℝ × ℝ, fourierKer (P.Gz u u' ζ) ξ p.1 p.2 := by
  rw [integral_complex_eq_prod]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  simp only [fourierKer, RefitParams.Gz, ← P.G_ofReal hu hu', add_re, ofReal_re, mul_re, I_re,
    I_im, ofReal_im, add_im, mul_im, dot]
  push_cast
  ring_nf

theorem RefitParams.hE_le (P : RefitParams) {u u' : ℂ} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    {γ₀ γc : ℝ} (hγc : 0 ≤ γc) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ζ : ℂ, ‖ζ‖ < γ₀ →
      ‖P.hE u u' ξ ζ‖ ≤ C * Real.exp (-(γc * ‖ξ‖)) := by
  obtain ⟨a, ha, hb⟩ := (P.gaussEntire u u').bound
  obtain ⟨C, hC⟩ := hb γc
  have hC0 : 0 ≤ C := by
    have h := hC 0 0 0 0 (by simpa using hγc) (by simpa using hγc)
    have := (norm_nonneg _).trans h
    simpa using this
  set K : ℝ := ∫ p : ℝ × ℝ, C * Real.exp (γ₀ ^ 2 / (2 * a)) *
    Real.exp (-(a / 2) * (p.1 ^ 2 + p.2 ^ 2)) with hK
  have hK0 : 0 ≤ K := integral_nonneg fun p ↦ by positivity
  refine ⟨‖(1 / (4 * (Real.pi : ℂ) ^ 2))‖ * K, by positivity, fun ξ ζ hζ ↦ ?_⟩
  unfold RefitParams.hE
  rw [norm_mul, P.hE_eq_prod hu hu', mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (P.gaussEntire_Gz u u' ζ).fourier_decay_of (by positivity : 0 < a / 2) hγc
    (P.Gz_bound u u' ha hC hγc hζ.le) ξ

theorem dot_ofReal_mul (r : ℝ) (v x : ℂ) : dot ((r : ℂ) * v) x = r * dot v x := by
  simp only [dot, mul_re, mul_im, ofReal_re, ofReal_im]; ring

theorem continuous_dot_right (v : ℂ) : Continuous fun x : ℂ ↦ dot v x := by
  unfold dot; fun_prop

theorem exp_line (ξ v w x : ℂ) :
    exp (-(I * (dot (ξ + (w.re : ℂ) * v) x : ℝ))) * exp ((dot ((w.im : ℂ) * v) x : ℝ)) =
      exp (-(I * (dot ξ x : ℝ))) * exp (-I * (dot v x : ℝ) * w) := by
  rw [← exp_add, ← exp_add, dot_add_left, dot_ofReal_mul, dot_ofReal_mul]
  congr 1
  apply Complex.ext <;> simp <;> ring

/-- `ĥ(ξ + w v)` for complex `w` is holomorphic: the strip hypothesis of Lemma S2.7. -/
theorem RefitParams.hE_differentiable (P : RefitParams) {u u' : ℂ} (hu : ‖u‖ = 1)
    (hu' : ‖u'‖ = 1) (ξ v : ℂ) :
    Differentiable ℂ fun w : ℂ ↦ P.hE u u' (ξ + (w.re : ℂ) * v) ((w.im : ℂ) * v) := by
  have e : (fun w : ℂ ↦ P.hE u u' (ξ + (w.re : ℂ) * v) ((w.im : ℂ) * v)) = fun w ↦
      (1 / (4 * (Real.pi : ℂ) ^ 2)) * ∫ x, P.h u u' x * exp (-(I * (dot ξ x : ℝ))) *
        exp (-I * (dot v x : ℝ) * w) := by
    funext w
    unfold RefitParams.hE
    congr 2; funext x
    rw [mul_assoc, exp_line, ← mul_assoc]
  rw [e]
  intro w₀
  refine DifferentiableAt.const_mul ?_ _
  set Γ : ℝ := (|w₀.im| + 1) * ‖v‖ + 2 with hΓ
  obtain ⟨C, hC0, hC⟩ := P.decay hu hu' Γ
  have hcont : ∀ w : ℂ, Continuous fun x ↦ P.h u u' x * exp (-(I * (dot ξ x : ℝ))) *
      exp (-I * (dot v x : ℝ) * w) := fun w ↦ by
    have h1 := P.continuous_h hu hu'
    have h2 := continuous_dot_right ξ
    have h3 := continuous_dot_right v
    fun_prop
  have hexp : ∀ w x : ℂ, ‖w - w₀‖ < 1 → ‖exp (-I * (dot v x : ℝ) * w)‖ ≤
      Real.exp ((|w₀.im| + 1) * ‖v‖ * ‖x‖) := by
    intro w x hw
    rw [Complex.norm_exp, Real.exp_le_exp]
    have h1 : (-I * (dot v x : ℝ) * w).re = dot v x * w.im := by simp
    rw [h1]
    have h2 : |w.im| ≤ |w₀.im| + 1 := by
      have := Complex.abs_im_le_norm (w - w₀)
      rw [sub_im] at this
      have := abs_sub_abs_le_abs_sub w.im w₀.im
      linarith
    have h3 := abs_dot_le v x
    calc dot v x * w.im ≤ |dot v x| * |w.im| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ (‖v‖ * ‖x‖) * (|w₀.im| + 1) := by gcongr
      _ = _ := by ring
  have hF : ∀ w x : ℂ, ‖w - w₀‖ < 1 → ‖P.h u u' x * exp (-(I * (dot ξ x : ℝ))) *
      exp (-I * (dot v x : ℝ) * w)‖ ≤ C * Real.exp (-(2 * ‖x‖)) := by
    intro w x hw
    rw [norm_mul, norm_mul, norm_exp_neg_I_mul, mul_one]
    calc ‖P.h u u' x‖ * ‖exp (-I * (dot v x : ℝ) * w)‖
        ≤ (C * Real.exp (-(Γ * ‖x‖))) * Real.exp ((|w₀.im| + 1) * ‖v‖ * ‖x‖) :=
          mul_le_mul (hC x) (hexp w x hw) (norm_nonneg _) (by positivity)
      _ = C * Real.exp (-(2 * ‖x‖)) := by
          rw [mul_assoc, ← Real.exp_add, hΓ]; ring_nf
  have hb : ∀ x : ℂ, ‖(((C * Real.exp (-(2 * ‖x‖))) : ℝ) : ℂ)‖ ≤ C * Real.exp (-(2 * ‖x‖)) :=
    fun x ↦ by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hbi := (integrable_of_le_exp (F := fun x : ℂ ↦ (((C * Real.exp (-(2 * ‖x‖))) : ℝ) : ℂ))
    (by fun_prop) two_pos hb).2.const_mul ‖v‖
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := w₀)
    (F := fun w x ↦ P.h u u' x * exp (-(I * (dot ξ x : ℝ))) * exp (-I * (dot v x : ℝ) * w))
    (F' := fun w x ↦ P.h u u' x * exp (-(I * (dot ξ x : ℝ))) * exp (-I * (dot v x : ℝ) * w) *
      (-I * (dot v x : ℝ)))
    (bound := fun x ↦ ‖v‖ * (‖x‖ * ‖(((C * Real.exp (-(2 * ‖x‖))) : ℝ) : ℂ)‖))
    (Metric.ball_mem_nhds w₀ one_pos)
    (Eventually.of_forall fun w ↦ (hcont w).aestronglyMeasurable)
    (integrable_of_le_exp (hcont w₀).aestronglyMeasurable two_pos
      (fun x ↦ hF w₀ x (by simp))).1
    ((hcont w₀).mul (by have := continuous_dot_right v; fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun x w hw ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      rw [norm_mul, norm_mul (-I), norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ C * Real.exp (-(2 * ‖x‖)))]
      calc ‖P.h u u' x * exp (-(I * (dot ξ x : ℝ))) * exp (-I * (dot v x : ℝ) * w)‖ *
            |dot v x| ≤ C * Real.exp (-(2 * ‖x‖)) * (‖v‖ * ‖x‖) :=
            mul_le_mul (hF w x hw) (abs_dot_le v x) (abs_nonneg _) (by positivity)
        _ = _ := by ring)
    hbi
    (Eventually.of_forall fun x w _ ↦ by
      have h := (((hasDerivAt_id' w).const_mul (-I * (dot v x : ℝ))).cexp).const_mul
        (P.h u u' x * exp (-(I * (dot ξ x : ℝ))))
      convert h using 1
      simp only [mul_one, neg_mul]
      ring)
  exact hd.2.differentiableAt

section FamilyExt

variable (P : RefitParams) {ι A : Type*} [Fintype ι] [Fintype A] {τh : ι → A → ℂ}
  (hτ : ∀ j α, ‖τh j α‖ = 1) (σ : A → ℕ)
include hτ

/-- **The refitted model satisfies the strip hypothesis of Lemma S2.7.** If the transforms of
the tight-binding data are those of the refitted functions, then for every `γ₀ > 0` and
`γ_c > 0` there is an extension `TBData.Ext` with these widths and rates. -/
theorem RefitParams.ext (D : TBData ι A)
    (hft : ∀ j α k β ξ, D.hhat j α k β ξ = (1 / (4 * (Real.pi : ℂ) ^ 2))
      * ∫ x, P.fam τh σ j α k β x * exp (-(I * (dot ξ x : ℝ))))
    {γ₀ γc : ℝ} (hγ₀ : 0 < γ₀) (hγc : 0 < γc) : ∃ X : D.Ext, X.γ₀ = γ₀ ∧ X.γc = γc := by
  have hu : ∀ (j : ι) (α : A) (n : ℕ), ‖(-1 : ℂ) ^ n * τh j α‖ = 1 :=
    fun j α n ↦ norm_neg_one_pow_mul (hτ j α) n
  obtain ⟨C, hC0, hC⟩ := uniform_of_finite (κ := ι × A × ι × A)
    (X := {p : ℂ × ℂ // ‖p.2‖ < γ₀})
    (F := fun i p ↦ ‖P.hE ((-1 : ℂ) ^ (σ i.2.1 + 2) * τh i.1 i.2.1)
      ((-1 : ℂ) ^ (σ i.2.2.2 + 1) * τh i.2.2.1 i.2.2.2) p.1.1 p.1.2‖)
    (g := fun p ↦ Real.exp (-(γc * ‖p.1.1‖))) (fun _ ↦ (Real.exp_pos _).le) (fun i ↦ by
      obtain ⟨C, hC0, hC⟩ := P.hE_le (hu i.1 i.2.1 _) (hu i.2.2.1 i.2.2.2 _) (γ₀ := γ₀) hγc.le
      exact ⟨C, hC0, fun p ↦ hC p.1.1 p.1.2 p.2⟩)
  let X : D.Ext :=
    { hhatE := fun j α k β ξ ζ ↦ P.hE ((-1 : ℂ) ^ (σ α + 2) * τh j α)
        ((-1 : ℂ) ^ (σ β + 1) * τh k β) ξ ζ
      γ₀ := γ₀
      γc := γc
      Cc := C
      γ₀_pos := hγ₀
      γc_pos := hγc
      Cc_nonneg := hC0
      hhatE_zero := fun j α k β ξ ↦ by rw [P.hE_zero, hft]; rfl
      hhatE_diff := fun j α k β ξ v ↦
        (P.hE_differentiable (hu j α _) (hu k β _) ξ v).differentiableOn
      hhatE_le := fun j α k β ξ ζ hζ ↦ hC (j, α, k, β) ⟨(ξ, ζ), hζ⟩ }
  exact ⟨X, rfl, rfl⟩

/-- The same for the parameters of the manuscript (Table `tab:refit`). -/
theorem refitTable_ext (D : TBData ι A)
    (hft : ∀ j α k β ξ, D.hhat j α k β ξ = (1 / (4 * (Real.pi : ℂ) ^ 2))
      * ∫ x, refitTable.fam τh σ j α k β x * exp (-(I * (dot ξ x : ℝ))))
    {γ₀ γc : ℝ} (hγ₀ : 0 < γ₀) (hγc : 0 < γc) : ∃ X : D.Ext, X.γ₀ = γ₀ ∧ X.γc = γc :=
  refitTable.ext hτ σ D hft hγ₀ hγc

end FamilyExt

end DosProofs
