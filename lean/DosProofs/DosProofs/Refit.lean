import DosProofs.ContourShift
import DosProofs.RealSpace
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Theorem S4.1: the refitted interlayer hopping functions

The refit `h̃ = V₀ + Ṽ₃[θ₃] + Ṽ₆[θ₆]` of the Fang–Kaxiras interlayer hopping functions
(manuscript (A.10), (A.15), `eq:refit`, `eq:hrefit`) satisfies Assumption 2.4 for every
`γ₁ > 0` and `γ₂ > 0` and Assumption 2.7 (hermiticity).

* `Ccos κ s = Σ (-1)ⁿ κ²ⁿ sⁿ/(2n)!`: entire, `Ccos κ (w²) = cos (κ w)`, `|Ccos κ s| ≤ e^{|κ|√|s|}`.
* `ExpType`: entire functions on `ℂ²` of exponential type; times a Gaussian they are
  `GaussEntire` (ContourShift), so their Fourier transforms decay like `e^{-t‖ξ‖}` for all `t`.
-/

namespace DosProofs

open Complex MeasureTheory Filter Topology

/-! ### The entire function `Ccos κ s = cos (κ √s)` -/

/-- The coefficients `(-1)ⁿ κ²ⁿ / (2n)!`. -/
noncomputable def cosCoeff (κ : ℝ) (n : ℕ) : ℂ :=
  (-1) ^ n * (κ : ℂ) ^ (2 * n) / ((2 * n).factorial : ℂ)

/-- `Ccos κ s = Σₙ (-1)ⁿ κ²ⁿ sⁿ / (2n)!`, the entire function with `Ccos κ (w²) = cos (κ w)`. -/
noncomputable def Ccos (κ : ℝ) : ℂ → ℂ :=
  FormalMultilinearSeries.ofScalarsSum (E := ℂ) (cosCoeff κ)

theorem Ccos_eq_tsum (κ : ℝ) (s : ℂ) : Ccos κ s = ∑' n, cosCoeff κ n * s ^ n := by
  simp [Ccos, FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul]

theorem norm_cosCoeff (κ : ℝ) (n : ℕ) :
    ‖cosCoeff κ n‖ = |κ| ^ (2 * n) / ((2 * n).factorial : ℝ) := by
  simp [cosCoeff, norm_pow, Complex.norm_real]

theorem cosCoeff_norm_mul_pow (κ : ℝ) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    ‖cosCoeff κ n‖ * r ^ n = (|κ| * √r) ^ (2 * n) / ((2 * n).factorial : ℝ) := by
  rw [norm_cosCoeff, mul_pow, pow_mul (√r), Real.sq_sqrt hr]
  ring

theorem summable_cosCoeff (κ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Summable fun n ↦ ‖cosCoeff κ n‖ * r ^ n := by
  simp_rw [cosCoeff_norm_mul_pow κ hr]
  exact (Real.hasSum_cosh _).summable

theorem radius_cosCoeff (κ : ℝ) :
    (FormalMultilinearSeries.ofScalars ℂ (cosCoeff κ)).radius = ⊤ := by
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
  simp_rw [FormalMultilinearSeries.ofScalars_norm]
  exact summable_cosCoeff κ r.2

theorem differentiable_Ccos (κ : ℝ) : Differentiable ℂ (Ccos κ) := by
  intro s
  have h := (FormalMultilinearSeries.ofScalars ℂ (cosCoeff κ)).hasFPowerSeriesOnBall
    (by rw [radius_cosCoeff]; exact ENNReal.zero_lt_top)
  rw [radius_cosCoeff] at h
  exact (h.analyticAt_of_mem (by simp)).differentiableAt

theorem Ccos_sq (κ : ℝ) (w : ℂ) : Ccos κ (w ^ 2) = cos (κ * w) := by
  rw [Ccos_eq_tsum, ← (Complex.hasSum_cos (κ * w)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [cosCoeff, mul_pow, ← pow_mul]
  ring

theorem cosh_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp x := by
  rw [Real.cosh_eq]
  have : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.2 (by linarith)
  linarith

theorem norm_Ccos_le (κ : ℝ) (s : ℂ) : ‖Ccos κ s‖ ≤ Real.exp (|κ| * √‖s‖) := by
  rw [Ccos_eq_tsum]
  have hs := summable_cosCoeff κ (norm_nonneg s)
  have hs' : Summable fun n ↦ ‖cosCoeff κ n * s ^ n‖ := by
    simpa [norm_mul, norm_pow] using hs
  calc ‖∑' n, cosCoeff κ n * s ^ n‖ ≤ ∑' n, ‖cosCoeff κ n * s ^ n‖ := norm_tsum_le_tsum_norm hs'
    _ = ∑' n, (|κ| * √‖s‖) ^ (2 * n) / ((2 * n).factorial : ℝ) := by
        refine tsum_congr fun n ↦ ?_
        rw [norm_mul, norm_pow, cosCoeff_norm_mul_pow κ (norm_nonneg s)]
    _ = Real.cosh (|κ| * √‖s‖) := (Real.hasSum_cosh _).tsum_eq
    _ ≤ Real.exp (|κ| * √‖s‖) := cosh_le_exp_of_nonneg (by positivity)

/-! ### Entire functions of exponential type on `ℂ²` -/

/-- `f : ℂ² → ℂ` is entire and `|f(z)| ≤ K e^{b(|z₁| + |z₂|)}`. -/
structure ExpType (f : ℂ × ℂ → ℂ) : Prop where
  diff : Differentiable ℂ f
  bound : ∃ b K : ℝ, 0 ≤ b ∧ 0 ≤ K ∧ ∀ p : ℂ × ℂ, ‖f p‖ ≤ K * Real.exp (b * (‖p.1‖ + ‖p.2‖))

namespace ExpType

theorem const (c : ℂ) : ExpType fun _ ↦ c :=
  ⟨differentiable_const c, 0, ‖c‖, le_rfl, norm_nonneg c, fun p ↦ by simp⟩

theorem le_exp_norm_add (p : ℂ × ℂ) : ‖p.1‖ + ‖p.2‖ ≤ Real.exp (1 * (‖p.1‖ + ‖p.2‖)) := by
  rw [one_mul]; linarith [Real.add_one_le_exp (‖p.1‖ + ‖p.2‖)]

theorem fst : ExpType fun p ↦ p.1 :=
  ⟨differentiable_fst, 1, 1, zero_le_one, zero_le_one, fun p ↦ by
    rw [one_mul]; linarith [le_exp_norm_add p, norm_nonneg p.2]⟩

theorem snd : ExpType fun p ↦ p.2 :=
  ⟨differentiable_snd, 1, 1, zero_le_one, zero_le_one, fun p ↦ by
    rw [one_mul]; linarith [le_exp_norm_add p, norm_nonneg p.1]⟩

theorem exp_le_max {b₁ b₂ t : ℝ} (ht : 0 ≤ t) :
    Real.exp (b₁ * t) ≤ Real.exp (max b₁ b₂ * t) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)

theorem add {f g : ℂ × ℂ → ℂ} (hf : ExpType f) (hg : ExpType g) : ExpType fun p ↦ f p + g p := by
  obtain ⟨b₁, K₁, hb₁, hK₁, h₁⟩ := hf.bound
  obtain ⟨b₂, K₂, hb₂, hK₂, h₂⟩ := hg.bound
  refine ⟨hf.diff.add hg.diff, max b₁ b₂, K₁ + K₂, le_max_of_le_left hb₁, by positivity,
    fun p ↦ ?_⟩
  have ht : 0 ≤ ‖p.1‖ + ‖p.2‖ := by positivity
  have e₁ := exp_le_max (b₁ := b₁) (b₂ := b₂) ht
  have e₂ := exp_le_max (b₂ := b₁) (b₁ := b₂) ht
  rw [max_comm] at e₂
  calc ‖f p + g p‖ ≤ ‖f p‖ + ‖g p‖ := norm_add_le _ _
    _ ≤ K₁ * Real.exp (b₁ * (‖p.1‖ + ‖p.2‖)) + K₂ * Real.exp (b₂ * (‖p.1‖ + ‖p.2‖)) :=
        add_le_add (h₁ p) (h₂ p)
    _ ≤ (K₁ + K₂) * Real.exp (max b₁ b₂ * (‖p.1‖ + ‖p.2‖)) := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left e₁ hK₁) (mul_le_mul_of_nonneg_left e₂ hK₂)

theorem mul {f g : ℂ × ℂ → ℂ} (hf : ExpType f) (hg : ExpType g) : ExpType fun p ↦ f p * g p := by
  obtain ⟨b₁, K₁, hb₁, hK₁, h₁⟩ := hf.bound
  obtain ⟨b₂, K₂, hb₂, hK₂, h₂⟩ := hg.bound
  refine ⟨hf.diff.mul hg.diff, b₁ + b₂, K₁ * K₂, by positivity, by positivity, fun p ↦ ?_⟩
  rw [norm_mul]
  calc ‖f p‖ * ‖g p‖
      ≤ (K₁ * Real.exp (b₁ * (‖p.1‖ + ‖p.2‖))) * (K₂ * Real.exp (b₂ * (‖p.1‖ + ‖p.2‖))) :=
        mul_le_mul (h₁ p) (h₂ p) (norm_nonneg _) (by positivity)
    _ = K₁ * K₂ * Real.exp ((b₁ + b₂) * (‖p.1‖ + ‖p.2‖)) := by
        rw [add_mul, Real.exp_add]; ring

theorem neg {f : ℂ × ℂ → ℂ} (hf : ExpType f) : ExpType fun p ↦ -f p := by
  obtain ⟨b, K, hb, hK, h⟩ := hf.bound
  exact ⟨hf.diff.neg, b, K, hb, hK, fun p ↦ by rw [norm_neg]; exact h p⟩

theorem sub {f g : ℂ × ℂ → ℂ} (hf : ExpType f) (hg : ExpType g) : ExpType fun p ↦ f p - g p := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem pow {f : ℂ × ℂ → ℂ} (hf : ExpType f) (n : ℕ) : ExpType fun p ↦ f p ^ n := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa [pow_succ] using ih.mul hf

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℂ × ℂ → ℂ} (hf : ∀ i, ExpType (f i)) :
    ExpType fun p ↦ ∑ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (hf i).add ih

theorem div_const {f : ℂ × ℂ → ℂ} (hf : ExpType f) (c : ℂ) : ExpType fun p ↦ f p / c := by
  simpa [div_eq_mul_inv] using hf.mul (const c⁻¹)

/-- `Ccos κ ((z₁² + z₂²)/a²)` is of exponential type `|κ|/a`. -/
theorem Ccos_comp (κ : ℝ) {a : ℝ} (ha : 0 < a) :
    ExpType fun p ↦ Ccos κ ((p.1 ^ 2 + p.2 ^ 2) / (a : ℂ) ^ 2) := by
  refine ⟨(differentiable_Ccos κ).comp (by fun_prop), |κ| / a, 1, by positivity, zero_le_one,
    fun p ↦ ?_⟩
  refine (norm_Ccos_le κ _).trans ?_
  rw [one_mul, Real.exp_le_exp]
  have hn : ‖(p.1 ^ 2 + p.2 ^ 2) / (a : ℂ) ^ 2‖ ≤ ((‖p.1‖ + ‖p.2‖) / a) ^ 2 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le, div_pow]
    gcongr
    calc ‖p.1 ^ 2 + p.2 ^ 2‖ ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
          have := norm_add_le (p.1 ^ 2) (p.2 ^ 2)
          rwa [norm_pow, norm_pow] at this
      _ ≤ (‖p.1‖ + ‖p.2‖) ^ 2 := by nlinarith [norm_nonneg p.1, norm_nonneg p.2]
  have hs : √‖(p.1 ^ 2 + p.2 ^ 2) / (a : ℂ) ^ 2‖ ≤ (‖p.1‖ + ‖p.2‖) / a := by
    calc _ ≤ √(((‖p.1‖ + ‖p.2‖) / a) ^ 2) := Real.sqrt_le_sqrt hn
      _ = _ := Real.sqrt_sq (by positivity)
  calc |κ| * √‖(p.1 ^ 2 + p.2 ^ 2) / (a : ℂ) ^ 2‖ ≤ |κ| * ((‖p.1‖ + ‖p.2‖) / a) :=
        mul_le_mul_of_nonneg_left hs (abs_nonneg κ)
    _ = |κ| / a * (‖p.1‖ + ‖p.2‖) := by ring

end ExpType

/-! ### Exponential type times a Gaussian -/

theorem norm_add_mul_I_le (x y : ℝ) : ‖(x : ℂ) + y * I‖ ≤ |x| + |y| := by
  calc ‖(x : ℂ) + y * I‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
    _ = |x| + |y| := by simp [Complex.norm_real]

theorem re_gauss_exponent (c x₁ x₂ y₁ y₂ : ℝ) :
    (-((c : ℂ) * (((x₁ : ℂ) + y₁ * I) ^ 2 + ((x₂ : ℂ) + y₂ * I) ^ 2))).re
      = -(c * (x₁ ^ 2 + x₂ ^ 2)) + c * (y₁ ^ 2 + y₂ ^ 2) := by
  simp only [neg_re, mul_re, ofReal_re, ofReal_im, add_re, add_im, pow_two, mul_im, I_re, I_im]
  ring

theorem lin_sub_sq_le {b c t : ℝ} (hc : 0 < c) :
    b * |t| - c * t ^ 2 ≤ b ^ 2 / (2 * c) - c / 2 * t ^ 2 := by
  have h := sq_nonneg (c * |t| - b)
  rw [← sq_abs t]
  have : b * |t| - c / 2 * |t| ^ 2 ≤ b ^ 2 / (2 * c) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith

/-- An entire function of exponential type times `e^{-c(z₁² + z₂²)}`, `c > 0`, is
`GaussEntire`. -/
theorem ExpType.gaussEntire {f : ℂ × ℂ → ℂ} (hf : ExpType f) {c : ℝ} (hc : 0 < c) :
    GaussEntire fun z₁ z₂ ↦ f (z₁, z₂) * exp (-((c : ℂ) * (z₁ ^ 2 + z₂ ^ 2))) := by
  have hd := hf.diff
  have hcont := hd.continuous
  obtain ⟨b, K, hb, hK, h⟩ := hf.bound
  refine ⟨fun z₂ ↦ by fun_prop, fun z₁ ↦ by fun_prop, by fun_prop, c / 2, by positivity,
    fun R ↦ ⟨K * Real.exp (2 * b * R + 2 * c * R ^ 2 + b ^ 2 / c), fun x₁ x₂ y₁ y₂ h₁ h₂ ↦ ?_⟩⟩
  rw [norm_mul, Complex.norm_exp, re_gauss_exponent]
  have hR : 0 ≤ R := (abs_nonneg y₁).trans h₁
  have n₁ := norm_add_mul_I_le x₁ y₁
  have n₂ := norm_add_mul_I_le x₂ y₂
  have hy₁ : y₁ ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have hy₂ : y₂ ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  have l₁ := lin_sub_sq_le (b := b) (t := x₁) hc
  have l₂ := lin_sub_sq_le (b := b) (t := x₂) hc
  have hfb : ‖f ((x₁ : ℂ) + y₁ * I, (x₂ : ℂ) + y₂ * I)‖ ≤ K * Real.exp (b * (|x₁| + |x₂| + 2 * R)) :=
    (h _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (by simp only; linarith) hb)) hK)
  calc ‖f ((x₁ : ℂ) + y₁ * I, (x₂ : ℂ) + y₂ * I)‖
        * Real.exp (-(c * (x₁ ^ 2 + x₂ ^ 2)) + c * (y₁ ^ 2 + y₂ ^ 2))
      ≤ K * Real.exp (b * (|x₁| + |x₂| + 2 * R))
        * Real.exp (-(c * (x₁ ^ 2 + x₂ ^ 2)) + c * (y₁ ^ 2 + y₂ ^ 2)) :=
        mul_le_mul_of_nonneg_right hfb (Real.exp_pos _).le
    _ = K * Real.exp (b * (|x₁| + |x₂| + 2 * R) - c * (x₁ ^ 2 + x₂ ^ 2)
          + c * (y₁ ^ 2 + y₂ ^ 2)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ K * Real.exp (2 * b * R + 2 * c * R ^ 2 + b ^ 2 / c + -(c / 2) * (x₁ ^ 2 + x₂ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
        have : b ^ 2 / (2 * c) + b ^ 2 / (2 * c) = b ^ 2 / c := by field_simp; ring
        nlinarith
    _ = K * Real.exp (2 * b * R + 2 * c * R ^ 2 + b ^ 2 / c)
          * Real.exp (-(c / 2) * (x₁ ^ 2 + x₂ ^ 2)) := by
        rw [mul_assoc K, ← Real.exp_add]

theorem GaussEntire.add {F G : ℂ → ℂ → ℂ} (hF : GaussEntire F) (hG : GaussEntire G) :
    GaussEntire fun z₁ z₂ ↦ F z₁ z₂ + G z₁ z₂ := by
  obtain ⟨a₁, ha₁, h₁⟩ := hF.bound
  obtain ⟨a₂, ha₂, h₂⟩ := hG.bound
  refine ⟨fun z₂ ↦ (hF.hol₁ z₂).add (hG.hol₁ z₂), fun z₁ ↦ (hF.hol₂ z₁).add (hG.hol₂ z₁),
    hF.cont.add hG.cont, min a₁ a₂, lt_min ha₁ ha₂, fun R ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := h₁ R
  obtain ⟨C₂, hC₂⟩ := h₂ R
  refine ⟨C₁ + C₂, fun x₁ x₂ y₁ y₂ hy₁ hy₂ ↦ ?_⟩
  have hq : 0 ≤ x₁ ^ 2 + x₂ ^ 2 := by positivity
  have e₁ : Real.exp (-a₁ * (x₁ ^ 2 + x₂ ^ 2)) ≤ Real.exp (-min a₁ a₂ * (x₁ ^ 2 + x₂ ^ 2)) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_left a₁ a₂])
  have e₂ : Real.exp (-a₂ * (x₁ ^ 2 + x₂ ^ 2)) ≤ Real.exp (-min a₁ a₂ * (x₁ ^ 2 + x₂ ^ 2)) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_right a₁ a₂])
  have k₁ := hC₁ x₁ x₂ y₁ y₂ hy₁ hy₂
  have k₂ := hC₂ x₁ x₂ y₁ y₂ hy₁ hy₂
  have c₁ : 0 ≤ C₁ := by
    by_contra hneg
    have := (norm_nonneg _).trans k₁
    nlinarith [Real.exp_pos (-a₁ * (x₁ ^ 2 + x₂ ^ 2))]
  have c₂ : 0 ≤ C₂ := by
    by_contra hneg
    have := (norm_nonneg _).trans k₂
    nlinarith [Real.exp_pos (-a₂ * (x₁ ^ 2 + x₂ ^ 2))]
  calc ‖F (x₁ + y₁ * I) (x₂ + y₂ * I) + G (x₁ + y₁ * I) (x₂ + y₂ * I)‖
      ≤ ‖F (x₁ + y₁ * I) (x₂ + y₂ * I)‖ + ‖G (x₁ + y₁ * I) (x₂ + y₂ * I)‖ := norm_add_le _ _
    _ ≤ C₁ * Real.exp (-min a₁ a₂ * (x₁ ^ 2 + x₂ ^ 2))
        + C₂ * Real.exp (-min a₁ a₂ * (x₁ ^ 2 + x₂ ^ 2)) :=
        add_le_add (k₁.trans (mul_le_mul_of_nonneg_left e₁ c₁))
          (k₂.trans (mul_le_mul_of_nonneg_left e₂ c₂))
    _ = (C₁ + C₂) * Real.exp (-min a₁ a₂ * (x₁ ^ 2 + x₂ ^ 2)) := by ring

/-! ### The refitted hopping function and its entire extension -/

/-- The generalized Laguerre polynomial
`L_n^{(m)}(y) = Σ_{k=0}^{n} (-1)ᵏ C(n+m, n-k) yᵏ / k!` (NIST DLMF 18.5.12 with `α = m`). -/
noncomputable def laguerre {K : Type*} [Field K] (m n : ℕ) (y : K) : K :=
  ∑ k ∈ Finset.range (n + 1), (-1) ^ k * ((n + m).choose (n - k) : K) * y ^ k / (k.factorial : K)

theorem laguerre_ofReal (m n : ℕ) (y : ℝ) :
    ((laguerre m n y : ℝ) : ℂ) = laguerre m n (y : ℂ) := by
  simp [laguerre]

/-- The parameters of the refit: lattice constant `a`, `λ₀, ξ₀, κ₀` of `V₀`, and the widths
`ξ̃₃, ξ̃₆`, degrees `n₃, n₆` and coefficients `λ̃_{3,n}, λ̃_{6,n}` of (`eq:refit`). -/
structure RefitParams where
  a : ℝ
  lam0 : ℝ
  ξ0 : ℝ
  κ0 : ℝ
  ξ3 : ℝ
  n3 : ℕ
  c3 : ℕ → ℝ
  ξ6 : ℝ
  n6 : ℕ
  c6 : ℕ → ℝ
  a_pos : 0 < a
  ξ0_pos : 0 < ξ0
  ξ3_pos : 0 < ξ3
  ξ6_pos : 0 < ξ6

/-- `Ṽ_m(r) = r^m e^{-ξ r²} Σ_{n=0}^{n_m} λ̃_{m,n} L_n^{(m)}(2ξ r²)`, (`eq:refit`). -/
noncomputable def refitV (m : ℕ) (ξ : ℝ) (nm : ℕ) (c : ℕ → ℝ) (r : ℝ) : ℝ :=
  r ^ m * Real.exp (-(ξ * r ^ 2)) * ∑ n ∈ Finset.range (nm + 1), c n * laguerre m n (2 * ξ * r ^ 2)

/-- `V₀(r) = λ₀ e^{-ξ₀ r²} cos(κ₀ r)`. -/
noncomputable def RefitParams.V0 (P : RefitParams) (r : ℝ) : ℝ :=
  P.lam0 * Real.exp (-(P.ξ0 * r ^ 2)) * Real.cos (P.κ0 * r)

/-- `cos(n cos⁻¹(r̂ · u))` with `r̂ = x/‖x‖`. -/
noncomputable def angular (n : ℕ) (u x : ℂ) : ℝ :=
  Real.cos (n * Real.arccos (dot (x / (‖x‖ : ℂ)) u))

/-- The refitted hopping function (`eq:hrefit`) at `x`, with `r = ‖x‖/a` and the angular
factors `[θ_n](r̂) = cos(n cos⁻¹(r̂·u)) + cos(n cos⁻¹(r̂·u'))`; for `h̃_{kβ}^{jα}`,
`u = (-1)^{α+2} τ̂_{jα}` and `u' = (-1)^{β+1} τ̂_{kβ}`. -/
noncomputable def RefitParams.hR (P : RefitParams) (u u' x : ℂ) : ℝ :=
  P.V0 (‖x‖ / P.a) + refitV 3 P.ξ3 P.n3 P.c3 (‖x‖ / P.a) * (angular 3 u x + angular 3 u' x)
    + refitV 6 P.ξ6 P.n6 P.c6 (‖x‖ / P.a) * (angular 6 u x + angular 6 u' x)

/-- The refitted hopping function as a complex-valued function. -/
noncomputable def RefitParams.h (P : RefitParams) (u u' x : ℂ) : ℂ := (P.hR u u' x : ℂ)

/-- `z₁² + z₂²` -/
def sq2 (p : ℂ × ℂ) : ℂ := p.1 ^ 2 + p.2 ^ 2
/-- `z · u = z₁ u₁ + z₂ u₂` -/
noncomputable def lin (u : ℂ) (p : ℂ × ℂ) : ℂ := p.1 * u.re + p.2 * u.im
/-- `a³ r³ cos(3 cos⁻¹(r̂·u)) = 4 (x·u)³ - 3 (x·u) ‖x‖²` -/
noncomputable def ang3 (u : ℂ) (p : ℂ × ℂ) : ℂ := 4 * lin u p ^ 3 - 3 * lin u p * sq2 p
/-- `a⁶ r⁶ cos(6 cos⁻¹(r̂·u)) = 2 (4 (x·u)³ - 3 (x·u) ‖x‖²)² - ‖x‖⁶` -/
noncomputable def ang6 (u : ℂ) (p : ℂ × ℂ) : ℂ := 2 * ang3 u p ^ 2 - sq2 p ^ 3
/-- `Σ λ̃_{m,n} L_n^{(m)}(2ξ s)` with `s = (z₁² + z₂²)/a²` -/
noncomputable def lagSum (m : ℕ) (ξ : ℝ) (nm : ℕ) (c : ℕ → ℝ) (a : ℝ) (p : ℂ × ℂ) : ℂ :=
  ∑ n ∈ Finset.range (nm + 1), (c n : ℂ) * laguerre m n (2 * ξ * sq2 p / (a : ℂ) ^ 2)

/-- The polynomial and `Ccos` factors of the entire extension. -/
noncomputable def RefitParams.e0 (P : RefitParams) (p : ℂ × ℂ) : ℂ :=
  P.lam0 * Ccos P.κ0 ((p.1 ^ 2 + p.2 ^ 2) / (P.a : ℂ) ^ 2)
noncomputable def RefitParams.e3 (P : RefitParams) (u u' : ℂ) (p : ℂ × ℂ) : ℂ :=
  (ang3 u p + ang3 u' p) / (P.a : ℂ) ^ 3 * lagSum 3 P.ξ3 P.n3 P.c3 P.a p
noncomputable def RefitParams.e6 (P : RefitParams) (u u' : ℂ) (p : ℂ × ℂ) : ℂ :=
  (ang6 u p + ang6 u' p) / (P.a : ℂ) ^ 6 * lagSum 6 P.ξ6 P.n6 P.c6 P.a p

/-- The entire extension of the refit to `ℂ²`. -/
noncomputable def RefitParams.G (P : RefitParams) (u u' : ℂ) (z₁ z₂ : ℂ) : ℂ :=
  (P.e0 (z₁, z₂) * exp (-(((P.ξ0 / P.a ^ 2 : ℝ) : ℂ) * (z₁ ^ 2 + z₂ ^ 2)))
    + P.e3 u u' (z₁, z₂) * exp (-(((P.ξ3 / P.a ^ 2 : ℝ) : ℂ) * (z₁ ^ 2 + z₂ ^ 2))))
    + P.e6 u u' (z₁, z₂) * exp (-(((P.ξ6 / P.a ^ 2 : ℝ) : ℂ) * (z₁ ^ 2 + z₂ ^ 2)))

theorem ExpType.congr {f g : ℂ × ℂ → ℂ} (hf : ExpType f) (h : ∀ p, f p = g p) : ExpType g := by
  have : f = g := funext h
  exact this ▸ hf

theorem ExpType.lin (u : ℂ) : ExpType (lin u) :=
  ((ExpType.fst.mul (ExpType.const _)).add (ExpType.snd.mul (ExpType.const _))).congr
    fun _ ↦ rfl

theorem ExpType.sq2 : ExpType sq2 :=
  ((ExpType.fst.pow 2).add (ExpType.snd.pow 2)).congr fun _ ↦ rfl

theorem ExpType.ang3 (u : ℂ) : ExpType (ang3 u) :=
  (((ExpType.const 4).mul ((ExpType.lin u).pow 3)).sub
    (((ExpType.const 3).mul (ExpType.lin u)).mul ExpType.sq2)).congr fun _ ↦ rfl

theorem ExpType.ang6 (u : ℂ) : ExpType (ang6 u) :=
  (((ExpType.const 2).mul ((ExpType.ang3 u).pow 2)).sub (ExpType.sq2.pow 3)).congr fun _ ↦ rfl

theorem ExpType.laguerre_comp {f : ℂ × ℂ → ℂ} (hf : ExpType f) (m n : ℕ) :
    ExpType fun p ↦ laguerre m n (f p) :=
  (ExpType.sum (Finset.range (n + 1)) fun k ↦
    (((ExpType.const _).mul (hf.pow k)).div_const _)).congr fun _ ↦ rfl

theorem ExpType.lagSum (m : ℕ) (ξ : ℝ) (nm : ℕ) (c : ℕ → ℝ) (a : ℝ) :
    ExpType (lagSum m ξ nm c a) :=
  (ExpType.sum (Finset.range (nm + 1)) fun n ↦ (ExpType.const _).mul
    ((((ExpType.const (2 * ξ)).mul ExpType.sq2).div_const _).laguerre_comp m n)).congr
    fun _ ↦ rfl

theorem RefitParams.gaussEntire (P : RefitParams) (u u' : ℂ) : GaussEntire (P.G u u') := by
  have h0 : ExpType P.e0 := ((ExpType.const _).mul (ExpType.Ccos_comp P.κ0 P.a_pos)).congr
    fun _ ↦ rfl
  have h3 : ExpType (P.e3 u u') :=
    ((((ExpType.ang3 u).add (ExpType.ang3 u')).div_const _).mul (ExpType.lagSum _ _ _ _ _)).congr
      fun _ ↦ rfl
  have h6 : ExpType (P.e6 u u') :=
    ((((ExpType.ang6 u).add (ExpType.ang6 u')).div_const _).mul (ExpType.lagSum _ _ _ _ _)).congr
      fun _ ↦ rfl
  have ha := P.a_pos
  have g0 := h0.gaussEntire (c := P.ξ0 / P.a ^ 2) (by have := P.ξ0_pos; positivity)
  have g3 := h3.gaussEntire (c := P.ξ3 / P.a ^ 2) (by have := P.ξ3_pos; positivity)
  have g6 := h6.gaussEntire (c := P.ξ6 / P.a ^ 2) (by have := P.ξ6_pos; positivity)
  exact (g0.add g3).add g6

/-! ### The extension restricted to `ℝ²` is the refit -/

theorem norm_sq_eq_re_im (x : ℂ) : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem dot_div_ofReal (x u : ℂ) (r : ℝ) : dot (x / (r : ℂ)) u = dot x u / r := by
  simp only [dot, Complex.div_ofReal_re, Complex.div_ofReal_im]; ring

/-- For a unit vector `u` and `x ≠ 0`, with `c = (x·u)/‖x‖`: `cos(3 cos⁻¹ c) = 4c³ - 3c`. -/
theorem angular_three {u x : ℂ} (hu : ‖u‖ = 1) (hx : x ≠ 0) :
    angular 3 u x = 4 * (dot x u / ‖x‖) ^ 3 - 3 * (dot x u / ‖x‖) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hc : |dot x u / ‖x‖| ≤ 1 := by
    rw [abs_div, abs_norm, div_le_one hn]; simpa [hu] using abs_dot_le x u
  rw [angular, dot_div_ofReal, Nat.cast_ofNat, Real.cos_three_mul,
    Real.cos_arccos (abs_le.1 hc).1 (abs_le.1 hc).2]

theorem angular_six {u x : ℂ} (hu : ‖u‖ = 1) (hx : x ≠ 0) :
    angular 6 u x = 2 * (4 * (dot x u / ‖x‖) ^ 3 - 3 * (dot x u / ‖x‖)) ^ 2 - 1 := by
  rw [← angular_three hu hx, angular, angular]
  rw [show ((6 : ℕ) : ℝ) * Real.arccos (dot (x / (‖x‖ : ℂ)) u)
      = 2 * (((3 : ℕ) : ℝ) * Real.arccos (dot (x / (‖x‖ : ℂ)) u)) by push_cast; ring,
    Real.cos_two_mul]

theorem r3_ang3 {N a d : ℝ} (hN : N ≠ 0) (ha : a ≠ 0) :
    (N / a) ^ 3 * (4 * (d / N) ^ 3 - 3 * (d / N)) = (4 * d ^ 3 - 3 * d * N ^ 2) / a ^ 3 := by
  field_simp

theorem r6_ang6 {N a d : ℝ} (hN : N ≠ 0) (ha : a ≠ 0) :
    (N / a) ^ 6 * (2 * (4 * (d / N) ^ 3 - 3 * (d / N)) ^ 2 - 1)
      = (2 * (4 * d ^ 3 - 3 * d * N ^ 2) ^ 2 - (N ^ 2) ^ 3) / a ^ 6 := by
  field_simp

theorem RefitParams.G_ofReal (P : RefitParams) {u u' : ℂ} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (x : ℂ) : P.G u u' x.re x.im = P.h u u' x := by
  have ha : P.a ≠ 0 := P.a_pos.ne'
  have hq : ((x.re : ℂ)) ^ 2 + (x.im : ℂ) ^ 2 = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [norm_sq_eq_re_im]; push_cast; ring
  have hC : Ccos P.κ0 (((x.re : ℂ) ^ 2 + (x.im : ℂ) ^ 2)
      / (P.a : ℂ) ^ 2) = ((Real.cos (P.κ0 * (‖x‖ / P.a)) : ℝ) : ℂ) := by
    rw [show (((x.re : ℂ) ^ 2 + (x.im : ℂ) ^ 2)
      / (P.a : ℂ) ^ 2) = (((‖x‖ / P.a : ℝ)) : ℂ) ^ 2 by rw [hq]; push_cast; ring,
      Ccos_sq]
    push_cast; ring_nf
  have hd : ∀ v : ℂ, lin v ((x.re : ℂ), (x.im : ℂ)) = ((dot x v : ℝ) : ℂ) := fun v ↦ by
    simp [lin, dot]
  have hs : sq2 ((x.re : ℂ), (x.im : ℂ)) = ((‖x‖ ^ 2 : ℝ) : ℂ) := hq
  simp only [RefitParams.G, RefitParams.e0, RefitParams.e3, RefitParams.e6]
  rw [hC]
  simp only [ang6, ang3, lagSum, hd, hs, hq]
  simp only [RefitParams.h, RefitParams.hR, RefitParams.V0, refitV]
  by_cases hx : x = 0
  · subst hx
    simp [dot]
  have hN : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [angular_three hu hx, angular_three hu' hx, angular_six hu hx, angular_six hu' hx]
  have e3 : (‖x‖ / P.a) ^ 3 * ((4 * (dot x u / ‖x‖) ^ 3 - 3 * (dot x u / ‖x‖))
      + (4 * (dot x u' / ‖x‖) ^ 3 - 3 * (dot x u' / ‖x‖)))
      = (4 * dot x u ^ 3 - 3 * dot x u * ‖x‖ ^ 2) / P.a ^ 3
        + (4 * dot x u' ^ 3 - 3 * dot x u' * ‖x‖ ^ 2) / P.a ^ 3 := by
    rw [mul_add, r3_ang3 hN ha, r3_ang3 hN ha]
  have e6 : (‖x‖ / P.a) ^ 6 * ((2 * (4 * (dot x u / ‖x‖) ^ 3 - 3 * (dot x u / ‖x‖)) ^ 2 - 1)
      + (2 * (4 * (dot x u' / ‖x‖) ^ 3 - 3 * (dot x u' / ‖x‖)) ^ 2 - 1))
      = (2 * (4 * dot x u ^ 3 - 3 * dot x u * ‖x‖ ^ 2) ^ 2 - (‖x‖ ^ 2) ^ 3) / P.a ^ 6
        + (2 * (4 * dot x u' ^ 3 - 3 * dot x u' * ‖x‖ ^ 2) ^ 2 - (‖x‖ ^ 2) ^ 3) / P.a ^ 6 := by
    rw [mul_add, r6_ang6 hN ha, r6_ang6 hN ha]
  have k : ∀ ξ : ℝ, ξ * (‖x‖ / P.a) ^ 2 = ξ / P.a ^ 2 * ‖x‖ ^ 2 := fun ξ ↦ by ring
  have k2 : ∀ ξ : ℝ, 2 * ξ * (‖x‖ / P.a) ^ 2 = 2 * ξ * ‖x‖ ^ 2 / P.a ^ 2 := fun ξ ↦ by ring
  simp only [k]
  rw [show ∀ (A B C D : ℝ), A ^ 3 * B * C * D = (A ^ 3 * D) * B * C from fun _ _ _ _ ↦ by ring,
    show ∀ (A B C D : ℝ), A ^ 6 * B * C * D = (A ^ 6 * D) * B * C from fun _ _ _ _ ↦ by ring,
    e3, e6]
  push_cast [laguerre_ofReal]
  ring_nf

/-! ### Theorem S4.1 for one refitted function -/

theorem RefitParams.h_eq_G (P : RefitParams) {u u' : ℂ} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) :
    P.h u u' = fun x ↦ P.G u u' x.re x.im :=
  funext fun x ↦ (P.G_ofReal hu hu' x).symm

theorem RefitParams.continuous_h (P : RefitParams) {u u' : ℂ} (hu : ‖u‖ = 1)
    (hu' : ‖u'‖ = 1) : Continuous (P.h u u') := by
  rw [P.h_eq_G hu hu']
  have hc := (P.gaussEntire u u').cont
  have h2 : Continuous fun x : ℂ ↦ ((x.re : ℂ), (x.im : ℂ)) := by fun_prop
  have h3 := hc.comp h2
  exact h3.congr fun x ↦ rfl

theorem gauss_le_exp {a γ t : ℝ} (ha : 0 < a) :
    Real.exp (-a * t ^ 2) ≤ Real.exp (γ ^ 2 / (4 * a)) * Real.exp (-(γ * t)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h := sq_nonneg (2 * a * t - γ)
  have : γ * t - a * t ^ 2 ≤ γ ^ 2 / (4 * a) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith

/-- **Spatial decay** (first supremum of Assumption 2.4) for every `γ₁`. -/
theorem RefitParams.decay (P : RefitParams) {u u' : ℂ} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (γ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, ‖P.h u u' x‖ ≤ C * Real.exp (-(γ * ‖x‖)) := by
  obtain ⟨a, ha, hb⟩ := (P.gaussEntire u u').bound
  obtain ⟨C, hC⟩ := hb 0
  have hC' : ∀ x : ℂ, ‖P.h u u' x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2) := fun x ↦ by
    have := hC x.re x.im 0 0 (by simp) (by simp)
    simp only [ofReal_zero, zero_mul, add_zero] at this
    rw [← P.G_ofReal hu hu', norm_sq_eq_re_im]
    exact this
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC' 0)
    simpa using this
  refine ⟨C * Real.exp (γ ^ 2 / (4 * a)), by positivity, fun x ↦ ?_⟩
  calc ‖P.h u u' x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2) := hC' x
    _ ≤ C * (Real.exp (γ ^ 2 / (4 * a)) * Real.exp (-(γ * ‖x‖))) :=
        mul_le_mul_of_nonneg_left (gauss_le_exp ha) hC0
    _ = _ := by ring

theorem integral_complex_eq_prod (f : ℂ → ℂ) :
    ∫ x : ℂ, f x = ∫ p : ℝ × ℝ, f (p.1 + p.2 * I) := by
  rw [← Complex.volume_preserving_equiv_real_prod.integral_comp' (fun p : ℝ × ℝ ↦ f (p.1 + p.2 * I))]
  simp [Complex.measurableEquivRealProd_apply, Complex.re_add_im]

/-- **Fourier decay** (second supremum of Assumption 2.4) for every `γ₂ ≥ 0`, with the
convention `ĥ(ξ) = (4π²)⁻¹ ∫ h(x) e^{-iξ·x} dx` of the manuscript. -/
theorem RefitParams.fourier_decay (P : RefitParams) {u u' : ℂ} (hu : ‖u‖ = 1)
    (hu' : ‖u'‖ = 1) {γ : ℝ} (hγ : 0 ≤ γ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℂ,
      ‖(1 / (4 * (Real.pi : ℂ) ^ 2)) * ∫ x, P.h u u' x * exp (-(I * (dot ξ x : ℝ)))‖
        ≤ C * Real.exp (-(γ * ‖ξ‖)) := by
  obtain ⟨C, hC⟩ := (P.gaussEntire u u').fourier_decay hγ
  have he : ∀ ξ : ℂ, ∫ x, P.h u u' x * exp (-(I * (dot ξ x : ℝ)))
      = ∫ p : ℝ × ℝ, fourierKer (P.G u u') ξ p.1 p.2 := fun ξ ↦ by
    rw [integral_complex_eq_prod]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only [fourierKer, ← P.G_ofReal hu hu', add_re, ofReal_re, mul_re, I_re, I_im,
      ofReal_im, add_im, mul_im, dot]
    push_cast
    ring_nf
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0)
    simpa using this
  refine ⟨‖(1 / (4 * (Real.pi : ℂ) ^ 2))‖ * C, by positivity, fun ξ ↦ ?_⟩
  rw [norm_mul, he, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC ξ) (norm_nonneg _)

theorem dot_neg_left (x u : ℂ) : dot (-x) u = -dot x u := by simp [dot]; ring
theorem dot_neg_right (x u : ℂ) : dot x (-u) = -dot x u := by simp [dot]; ring

theorem angular_neg (n : ℕ) (u x : ℂ) : angular n (-u) x = angular n u (-x) := by
  simp only [angular, norm_neg, neg_div, dot_neg_left, dot_neg_right]

/-- **Hermiticity** (Assumption 2.7): with `u = (-1)^{α+2} τ̂_{jα}`, `u' = (-1)^{β+1} τ̂_{kβ}`,
the function `h̃_{jα}^{kβ}` has the vectors `-u'`, `-u`, and
`h̃_{jα}^{kβ}(x) = conj (h̃_{kβ}^{jα}(-x))`. -/
theorem RefitParams.herm (P : RefitParams) (u u' x : ℂ) :
    P.h (-u') (-u) x = (starRingEnd ℂ) (P.h u u' (-x)) := by
  simp only [RefitParams.h, Complex.conj_ofReal, RefitParams.hR, norm_neg, angular_neg]
  ring_nf

/-! ### Theorem S4.1 for all orbital pairs of the trilayer -/

/-- The refitted interlayer hopping function `h̃_{kβ}^{jα}` (`eq:hrefit`), with
`u = (-1)^{α+2} τ̂_{jα}` and `u' = (-1)^{β+1} τ̂_{kβ}`; `σ α ∈ ℕ` is the exponent of `α`
(`A` counts as `0` and `B` as `1`). -/
noncomputable def RefitParams.fam (P : RefitParams) {ι A : Type*} (τh : ι → A → ℂ) (σ : A → ℕ)
    (j : ι) (α : A) (k : ι) (β : A) : ℂ → ℂ :=
  P.h ((-1 : ℂ) ^ (σ α + 2) * τh j α) ((-1 : ℂ) ^ (σ β + 1) * τh k β)

theorem norm_neg_one_pow_mul {τ : ℂ} (hτ : ‖τ‖ = 1) (n : ℕ) : ‖(-1 : ℂ) ^ n * τ‖ = 1 := by
  simp [hτ]

theorem uniform_of_finite {κ X : Type*} [Fintype κ] {F : κ → X → ℝ} {g : X → ℝ}
    (hg : ∀ x, 0 ≤ g x) (h : ∀ i, ∃ C, 0 ≤ C ∧ ∀ x, F i x ≤ C * g x) :
    ∃ C, 0 ≤ C ∧ ∀ i x, F i x ≤ C * g x := by
  choose C hC0 hC using h
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ ↦ hC0 i, fun i x ↦ (hC i x).trans
    (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ ↦ hC0 j) (Finset.mem_univ i)) (hg x))⟩

section Family

variable (P : RefitParams) {ι A : Type*} {τh : ι → A → ℂ} (hτ : ∀ j α, ‖τh j α‖ = 1)
  (σ : A → ℕ)
include hτ

theorem RefitParams.fam_continuous (j : ι) (α : A) (k : ι) (β : A) :
    Continuous (P.fam τh σ j α k β) :=
  P.continuous_h (norm_neg_one_pow_mul (hτ j α) _) (norm_neg_one_pow_mul (hτ k β) _)

omit hτ in
/-- **Theorem S4.1, hermiticity** (Assumption 2.7):
`h̃_{jα}^{kβ}(x) = conj (h̃_{kβ}^{jα}(-x))`. -/
theorem RefitParams.fam_herm (j : ι) (α : A) (k : ι) (β : A) (x : ℂ) :
    P.fam τh σ k β j α x = (starRingEnd ℂ) (P.fam τh σ j α k β (-x)) := by
  have e : ∀ (n : ℕ) (τ : ℂ), (-1 : ℂ) ^ (n + 2) * τ = -((-1 : ℂ) ^ (n + 1) * τ) :=
    fun n τ ↦ by ring
  have e' : ∀ (n : ℕ) (τ : ℂ), (-1 : ℂ) ^ (n + 1) * τ = -((-1 : ℂ) ^ (n + 2) * τ) :=
    fun n τ ↦ by ring
  simp only [RefitParams.fam]
  rw [e (σ β), e' (σ α)]
  exact P.herm _ _ x

variable [Fintype ι] [Fintype A]

/-- **Theorem S4.1, spatial decay**: for every `γ₁`, one constant for all orbital pairs. -/
theorem RefitParams.fam_decay (γ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ι × A × ι × A) (x : ℂ),
    ‖P.fam τh σ i.1 i.2.1 i.2.2.1 i.2.2.2 x‖ ≤ C * Real.exp (-(γ * ‖x‖)) :=
  uniform_of_finite (fun _ ↦ (Real.exp_pos _).le) fun _ ↦
    P.decay (norm_neg_one_pow_mul (hτ _ _) _) (norm_neg_one_pow_mul (hτ _ _) _) γ

/-- **Theorem S4.1, Fourier decay**: for every `γ₂ ≥ 0`, one constant for all orbital pairs. -/
theorem RefitParams.fam_fourier_decay {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ι × A × ι × A) (ξ : ℂ),
      ‖(1 / (4 * (Real.pi : ℂ) ^ 2))
          * ∫ x, P.fam τh σ i.1 i.2.1 i.2.2.1 i.2.2.2 x * exp (-(I * (dot ξ x : ℝ)))‖
        ≤ C * Real.exp (-(γ * ‖ξ‖)) :=
  uniform_of_finite (fun _ ↦ (Real.exp_pos _).le) fun _ ↦
    P.fourier_decay (norm_neg_one_pow_mul (hτ _ _) _) (norm_neg_one_pow_mul (hτ _ _) _) hγ

/-- **Theorem S4.1** in the form used by the library: if the transforms `D.hhat` of a
tight-binding model are those of the refitted functions, then the refitted functions are real
space hopping data (`RealData`: continuity, decay at any prescribed rate `γ₁ > 0`, the
transform, hermiticity), and `D.hhat` decays at any rate `γ₂ ≥ 0`. -/
theorem RefitParams.realData (D : TBData ι A)
    (hft : ∀ j α k β ξ, D.hhat j α k β ξ = (1 / (4 * (Real.pi : ℂ) ^ 2))
      * ∫ x, P.fam τh σ j α k β x * exp (-(I * (dot ξ x : ℝ))))
    {γ₁ : ℝ} (hγ₁ : 0 < γ₁) {γ₂ : ℝ} (hγ₂ : 0 ≤ γ₂) :
    (∃ R : D.RealData, R.hre = P.fam τh σ ∧ R.γr = γ₁) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j α k β ξ, ‖D.hhat j α k β ξ‖ ≤ C * Real.exp (-(γ₂ * ‖ξ‖)) := by
  obtain ⟨C₁, hnn₁, hC₁⟩ := P.fam_decay hτ σ γ₁
  obtain ⟨C₂, hnn₂, hC₂⟩ := P.fam_fourier_decay hτ σ hγ₂
  let R : D.RealData :=
    { hre := P.fam τh σ
      Cr := C₁
      γr := γ₁
      Cr_nonneg := hnn₁
      γr_pos := hγ₁
      cont := P.fam_continuous hτ σ
      le := fun j α k β x ↦ hC₁ (j, α, k, β) x
      ft := hft
      herm := P.fam_herm σ }
  refine ⟨⟨R, rfl, rfl⟩, C₂, hnn₂, fun j α k β ξ ↦ ?_⟩
  rw [hft]
  exact hC₂ (j, α, k, β) ξ

end Family

/-- The parameters of the manuscript: `a = 1.42√3`, `λ₀, ξ₀, κ₀` of Table `tab:interParam`
and `ξ̃_m, λ̃_{m,n}` of Table `tab:refit` (`n₃ = 6`, `n₆ = 7`). -/
noncomputable def refitTable : RefitParams where
  a := 1.42 * √3
  lam0 := 0.3155
  ξ0 := 1.7543
  κ0 := 2.0010
  ξ3 := 4.3068
  n3 := 6
  c3 := fun n ↦ [-0.803373, 0.284918, -0.0875052, 0.0228126, -0.00598521, 0.00118628,
    -0.000385441].getD n 0
  ξ6 := 2.6884
  n6 := 7
  c6 := fun n ↦ [-0.0916305, 0.0202163, -0.00197556, -0.00129062, 0.000795897, -0.000305824,
    7.05733e-5, -1.78057e-5].getD n 0
  a_pos := by positivity
  ξ0_pos := by norm_num
  ξ3_pos := by norm_num
  ξ6_pos := by norm_num

/-- **Theorem S4.1** for the parameters of the manuscript. -/
theorem refitTable_realData {ι A : Type*} [Fintype ι] [Fintype A] {τh : ι → A → ℂ}
    (hτ : ∀ j α, ‖τh j α‖ = 1) (σ : A → ℕ) (D : TBData ι A)
    (hft : ∀ j α k β ξ, D.hhat j α k β ξ = (1 / (4 * (Real.pi : ℂ) ^ 2))
      * ∫ x, refitTable.fam τh σ j α k β x * exp (-(I * (dot ξ x : ℝ))))
    {γ₁ : ℝ} (hγ₁ : 0 < γ₁) {γ₂ : ℝ} (hγ₂ : 0 ≤ γ₂) :
    (∃ R : D.RealData, R.hre = refitTable.fam τh σ ∧ R.γr = γ₁) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j α k β ξ, ‖D.hhat j α k β ξ‖ ≤ C * Real.exp (-(γ₂ * ‖ξ‖)) :=
  refitTable.realData hτ σ D hft hγ₁ hγ₂

end DosProofs
