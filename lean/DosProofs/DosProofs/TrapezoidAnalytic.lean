import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.CauchyIntegral
import DosProofs.Trapezoid

/-!
# The trapezoidal rule for periodic functions that are holomorphic in a strip

This is Theorem 9.28 of Kress, *Numerical Analysis* (Springer, 1998), which the proof of
Lemma 2.2 cites, with its proof: the Fourier coefficients are bounded by shifting the contour,
and the error of the rule is the sum of the aliased coefficients (`DosProofs.trapezoid_error`).

* `StripPeriodic g ρ M`: `g` is continuous on `|Im z| ≤ ρ`, holomorphic on `|Im z| < ρ`,
  `1`-periodic and bounded by `M` there.
* `StripPeriodic.norm_coeff_le`: `|∫_0^1 g(x) e^{-2πimx} dx| ≤ M e^{-2πρ|m|}`.
* `StripPeriodic.trapezoid`:
  `|(1/N) ∑_{k<N} g(k/N) - ∫_0^1 g| ≤ 2M / (e^{2πρN} - 1)`.
* `trapezoid_2d`: the rule on `[0,1]²` for a continuous function that extends to such a
  function in each variable, the other variable being real:
  the error is at most `4M / (e^{2πρN} - 1)`.
-/

namespace DosProofs

open Complex MeasureTheory Finset

/-- `g` is continuous on the closed strip `|Im z| ≤ ρ`, holomorphic in its interior,
`1`-periodic and bounded by `M`. -/
structure StripPeriodic (g : ℂ → ℂ) (ρ M : ℝ) : Prop where
  cont : ContinuousOn g {z | |z.im| ≤ ρ}
  diff : DifferentiableOn ℂ g {z | |z.im| < ρ}
  per : ∀ z, |z.im| ≤ ρ → g (z + 1) = g z
  bound : ∀ z, |z.im| ≤ ρ → ‖g z‖ ≤ M

theorem uIcc_abs_le {y t : ℝ} (ht : t ∈ Set.uIcc 0 y) : |t| ≤ |y| := by
  rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
  · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith

theorem re_neg_two_pi_I_mul (m : ℤ) (x y : ℝ) :
    (-(2 * Real.pi * I * m * ((x : ℂ) + y * I))).re = 2 * Real.pi * m * y := by
  simp

/-- Shift of the contour: the Fourier integral over a period can be taken along any line
`Im z = y` of the strip. -/
theorem StripPeriodic.integral_shift {g : ℂ → ℂ} {ρ M : ℝ} (h : StripPeriodic g ρ M) (m : ℤ)
    {y : ℝ} (hy : |y| ≤ ρ) :
    ∫ x in (0 : ℝ)..1, g x * cexp (-(2 * Real.pi * I * m * x))
      = ∫ x in (0 : ℝ)..1, g ((x : ℂ) + y * I)
          * cexp (-(2 * Real.pi * I * m * ((x : ℂ) + y * I))) := by
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun z ↦ g z * cexp (-(2 * Real.pi * I * m * z)) :=
    ⟨_, rfl⟩
  have hexp : Differentiable ℂ fun z : ℂ ↦ cexp (-(2 * Real.pi * I * m * z)) := by fun_prop
  have hFc : ContinuousOn F {z | |z.im| ≤ ρ} := by
    rw [hF]; exact h.cont.mul hexp.continuous.continuousOn
  have hFd : DifferentiableOn ℂ F {z | |z.im| < ρ} := by
    rw [hF]; exact h.diff.mul hexp.differentiableOn
  have hrect : (∫ x : ℝ in (0 : ℝ)..1, F (x + ((0 : ℝ) : ℂ) * I))
      - (∫ x : ℝ in (0 : ℝ)..1, F (x + ((y : ℝ) : ℂ) * I))
      + I • (∫ t : ℝ in (0 : ℝ)..y, F (((1 : ℝ) : ℂ) + t * I))
      - I • (∫ t : ℝ in (0 : ℝ)..y, F (((0 : ℝ) : ℂ) + t * I)) = 0 := by
    refine Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F
      ⟨0, 0⟩ ⟨1, y⟩ (hFc.mono ?_) (hFd.mono ?_)
    · intro z hz
      exact (uIcc_abs_le hz.2).trans hy
    · intro z hz
      have h2 : z.im ∈ Set.Ioo (min 0 y) (max 0 y) := hz.2
      show |z.im| < ρ
      refine lt_of_lt_of_le ?_ hy
      rw [abs_lt]
      have h3 : -|y| ≤ min 0 y := le_min (neg_nonpos.mpr (abs_nonneg y)) (neg_abs_le y)
      have h4 : max 0 y ≤ |y| := max_le (abs_nonneg y) (le_abs_self y)
      exact ⟨lt_of_le_of_lt h3 h2.1, lt_of_lt_of_le h2.2 h4⟩
  have hside : ∫ t : ℝ in (0 : ℝ)..y, F (((1 : ℝ) : ℂ) + t * I)
      = ∫ t : ℝ in (0 : ℝ)..y, F (((0 : ℝ) : ℂ) + t * I) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht' : |(((0 : ℝ) : ℂ) + t * I).im| ≤ ρ := by
      have : (((0 : ℝ) : ℂ) + t * I).im = t := by simp
      rw [this]
      exact (uIcc_abs_le ht).trans hy
    have e1 : (((1 : ℝ) : ℂ) + t * I) = (((0 : ℝ) : ℂ) + t * I) + 1 := by push_cast; ring
    rw [hF]
    simp only
    rw [e1, h.per _ ht']
    congr 1
    have e2 : -(2 * Real.pi * I * m * (((0 : ℝ) : ℂ) + t * I + 1))
        = -(2 * Real.pi * I * m * (((0 : ℝ) : ℂ) + t * I)) + ((-m : ℤ) : ℂ) * (2 * Real.pi * I) := by
      push_cast; ring
    rw [e2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hside, add_sub_cancel_right] at hrect
  have h3 := sub_eq_zero.mp hrect
  simp only [ofReal_zero, zero_mul, add_zero] at h3
  rw [hF] at h3
  exact h3

/-- **Decay of the Fourier coefficients.** -/
theorem StripPeriodic.norm_coeff_le {g : ℂ → ℂ} {ρ M : ℝ} (h : StripPeriodic g ρ M)
    (hρ : 0 ≤ ρ) (m : ℤ) :
    ‖∫ x in (0 : ℝ)..1, g x * cexp (-(2 * Real.pi * I * m * x))‖
      ≤ M * Real.exp (-(2 * Real.pi * ρ * m.natAbs)) := by
  obtain ⟨y, hy, hmy⟩ : ∃ y : ℝ, |y| ≤ ρ ∧ (m : ℝ) * y = -(ρ * m.natAbs) := by
    rcases le_total 0 m with hm | hm
    · refine ⟨-ρ, by rw [abs_neg, abs_of_nonneg hρ], ?_⟩
      have : ((m.natAbs : ℕ) : ℝ) = (m : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast hm)]
      rw [this]; ring
    · refine ⟨ρ, by rw [abs_of_nonneg hρ], ?_⟩
      have : ((m.natAbs : ℕ) : ℝ) = -(m : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonpos (by exact_mod_cast hm)]
      rw [this]; ring
  rw [h.integral_shift m hy]
  have hb : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ‖g ((x : ℂ) + y * I)
      * cexp (-(2 * Real.pi * I * m * ((x : ℂ) + y * I)))‖
        ≤ M * Real.exp (-(2 * Real.pi * ρ * m.natAbs)) := by
    intro x _
    rw [norm_mul, Complex.norm_exp, re_neg_two_pi_I_mul]
    have hz : |((x : ℂ) + y * I).im| ≤ ρ := by
      have : ((x : ℂ) + y * I).im = y := by simp
      rw [this]; exact hy
    have h1 := h.bound _ hz
    have h2 : 2 * Real.pi * m * y = -(2 * Real.pi * ρ * m.natAbs) := by
      rw [mul_assoc, hmy]; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simpa using this

local instance factOne : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- **The trapezoidal rule for periodic functions holomorphic in a strip**
(Kress, Theorem 9.28). -/
theorem StripPeriodic.trapezoid {g : ℂ → ℂ} {ρ M : ℝ} (h : StripPeriodic g ρ M) (hρ : 0 < ρ)
    (N : ℕ) (hN : 0 < N) :
    ‖(1 / (N : ℂ)) * ∑ k ∈ range N, g ((k : ℂ) / N) - ∫ x in (0 : ℝ)..1, g x‖
      ≤ 2 * M / (Real.exp (2 * Real.pi * ρ * N) - 1) := by
  have hreal : ∀ x : ℝ, |(x : ℂ).im| ≤ ρ := fun x ↦ by
    rw [Complex.ofReal_im, abs_zero]; exact hρ.le
  have hM : 0 ≤ M := (norm_nonneg _).trans (h.bound 0 (by simpa using hρ.le))
  have hper : Function.Periodic (fun x : ℝ ↦ g x) 1 := fun x ↦ by
    have := h.per (x : ℂ) (hreal x)
    show g ((x + 1 : ℝ) : ℂ) = g x
    rw [← this]; push_cast; rfl
  have hcont : Continuous fun x : ℝ ↦ g x :=
    h.cont.comp_continuous continuous_ofReal hreal
  obtain ⟨gC, hgC⟩ : ∃ gC : C(AddCircle (1 : ℝ), ℂ), ∀ x : ℝ, gC (x : AddCircle (1 : ℝ)) = g x :=
    ⟨⟨hper.lift, continuous_coinduced_dom.mpr hcont⟩, fun x ↦ rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ → ℂ,
      ∀ m, c m = ∫ x in (0 : ℝ)..1, g x * cexp (-(2 * Real.pi * I * m * x)) := ⟨_, fun m ↦ rfl⟩
  have hcoef : ∀ m : ℤ, fourierCoeff gC m = c m := by
    intro m
    rw [fourierCoeff_eq_intervalIntegral _ m 0, zero_add, one_div_one, one_smul, hc]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [fourier_coe_apply, smul_eq_mul, hgC]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have hbound : ∀ m : ℤ, ‖c m‖ ≤ M * Real.exp (-(2 * Real.pi * ρ * m.natAbs)) := fun m ↦ by
    rw [hc]; exact h.norm_coeff_le hρ.le m
  have hsum : Summable (fourierCoeff gC) := by
    refine Summable.of_norm ?_
    have hr0 : 0 ≤ Real.exp (-(2 * Real.pi * ρ)) := (Real.exp_pos _).le
    have hr1 : Real.exp (-(2 * Real.pi * ρ)) < 1 := by
      rw [Real.exp_lt_one_iff]
      have : 0 < 2 * Real.pi * ρ := by positivity
      linarith
    have hgeo : Summable fun n : ℕ ↦ M * Real.exp (-(2 * Real.pi * ρ)) ^ n :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left M
    have hmaj : Summable fun m : ℤ ↦ M * Real.exp (-(2 * Real.pi * ρ)) ^ m.natAbs := by
      refine Summable.of_nat_of_neg ?_ ?_
      · simpa using hgeo
      · simpa using hgeo
    refine Summable.of_nonneg_of_le (fun m ↦ norm_nonneg _) (fun m ↦ ?_) hmaj
    rw [hcoef]
    refine (hbound m).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 2
    ring
  have hpt : ∀ k : ℕ, g ((k : ℂ) / N)
      = ∑' m : ℤ, c m * cexp (2 * Real.pi * I * m * k / N) := by
    intro k
    have hZ := has_pointwise_sum_fourier_series_of_summable hsum
      (((k : ℝ) / N : ℝ) : AddCircle (1 : ℝ))
    rw [hgC] at hZ
    have e : ((((k : ℝ) / N : ℝ)) : ℂ) = (k : ℂ) / N := by push_cast; rfl
    rw [e] at hZ
    rw [← hZ.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    rw [hcoef, fourier_coe_apply, smul_eq_mul]
    congr 2
    push_cast
    ring
  have hmain := trapezoid_error c M (2 * Real.pi * ρ) (by positivity) hbound N hN
  have hc0 : c 0 = ∫ x in (0 : ℝ)..1, g x := by
    rw [hc]; simp
  have hsumeq : ∑ k ∈ range N, ∑' m : ℤ, c m * cexp (2 * Real.pi * I * m * k / N)
      = ∑ k ∈ range N, g ((k : ℂ) / N) := sum_congr rfl fun k _ ↦ (hpt k).symm
  rw [hc0, hsumeq] at hmain
  exact hmain

/-- **The trapezoidal rule on the square** for a continuous function that extends, in each
variable separately and for every real value of the other variable, to a `1`-periodic function
holomorphic in a strip of width `ρ` and bounded by `M`. This is the iteration used in the proof
of Lemma 2.2. -/
theorem trapezoid_2d (G : ℝ → ℝ → ℂ) (hG : Continuous (Function.uncurry G)) {ρ M : ℝ}
    (hρ : 0 < ρ)
    (h1 : ∀ x₂ : ℝ, ∃ g : ℂ → ℂ, StripPeriodic g ρ M ∧ ∀ x₁ : ℝ, g x₁ = G x₁ x₂)
    (h2 : ∀ x₁ : ℝ, ∃ g : ℂ → ℂ, StripPeriodic g ρ M ∧ ∀ x₂ : ℝ, g x₂ = G x₁ x₂)
    (N : ℕ) (hN : 0 < N) :
    ‖(1 / (N : ℂ)) ^ 2 * ∑ k₁ ∈ range N, ∑ k₂ ∈ range N, G ((k₁ : ℝ) / N) ((k₂ : ℝ) / N)
        - ∫ x₂ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, G x₁ x₂‖
      ≤ 4 * M / (Real.exp (2 * Real.pi * ρ * N) - 1) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * M / (Real.exp (2 * Real.pi * ρ * N) - 1) := ⟨_, rfl⟩
  have hA : ∀ x₂ : ℝ, ‖(1 / (N : ℂ)) * ∑ k₁ ∈ range N, G ((k₁ : ℝ) / N) x₂
      - ∫ x₁ in (0 : ℝ)..1, G x₁ x₂‖ ≤ B := by
    intro x₂
    obtain ⟨g, hg, hgG⟩ := h1 x₂
    have := hg.trapezoid hρ N hN
    have e1 : ∀ k : ℕ, g ((k : ℂ) / N) = G ((k : ℝ) / N) x₂ := fun k ↦ by
      rw [← hgG]; push_cast; rfl
    simp only [e1, hgG] at this
    rw [hB]; exact this
  have hC : ∀ x₁ : ℝ, ‖(1 / (N : ℂ)) * ∑ k₂ ∈ range N, G x₁ ((k₂ : ℝ) / N)
      - ∫ x₂ in (0 : ℝ)..1, G x₁ x₂‖ ≤ B := by
    intro x₁
    obtain ⟨g, hg, hgG⟩ := h2 x₁
    have := hg.trapezoid hρ N hN
    have e1 : ∀ k : ℕ, g ((k : ℂ) / N) = G x₁ ((k : ℝ) / N) := fun k ↦ by
      rw [← hgG]; push_cast; rfl
    simp only [e1, hgG] at this
    rw [hB]; exact this
  have hcont2 : ∀ x₁ : ℝ, Continuous fun x₂ : ℝ ↦ G x₁ x₂ := fun x₁ ↦
    hG.comp (Continuous.prodMk continuous_const continuous_id)
  have hI : Continuous fun x₂ : ℝ ↦ ∫ x₁ in (0 : ℝ)..1, G x₁ x₂ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x₂ x₁ ↦ G x₁ x₂) (hG.comp continuous_swap) 0 1
  have hSc : Continuous fun x₂ : ℝ ↦ (1 / (N : ℂ)) * ∑ k₁ ∈ range N, G ((k₁ : ℝ) / N) x₂ :=
    continuous_const.mul (continuous_finsetSum _ fun k _ ↦ hcont2 _)
  have hT2 : ‖∫ x₂ in (0 : ℝ)..1, ((1 / (N : ℂ)) * ∑ k₁ ∈ range N, G ((k₁ : ℝ) / N) x₂
      - ∫ x₁ in (0 : ℝ)..1, G x₁ x₂)‖ ≤ B := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun x₂ : ℝ ↦ (1 / (N : ℂ)) * ∑ k₁ ∈ range N, G ((k₁ : ℝ) / N) x₂
        - ∫ x₁ in (0 : ℝ)..1, G x₁ x₂) (C := B) (fun x₂ _ ↦ hA x₂)
    simpa using this
  have hsplit : ∫ x₂ in (0 : ℝ)..1, ((1 / (N : ℂ)) * ∑ k₁ ∈ range N, G ((k₁ : ℝ) / N) x₂
        - ∫ x₁ in (0 : ℝ)..1, G x₁ x₂)
      = (1 / (N : ℂ)) * ∑ k₁ ∈ range N, (∫ x₂ in (0 : ℝ)..1, G ((k₁ : ℝ) / N) x₂)
        - ∫ x₂ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, G x₁ x₂ := by
    rw [intervalIntegral.integral_sub (hSc.intervalIntegrable _ _) (hI.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun k _ ↦ (hcont2 _).intervalIntegrable _ _]
  have hT1 : ‖(1 / (N : ℂ)) * ∑ k₁ ∈ range N,
      ((1 / (N : ℂ)) * ∑ k₂ ∈ range N, G ((k₁ : ℝ) / N) ((k₂ : ℝ) / N)
        - ∫ x₂ in (0 : ℝ)..1, G ((k₁ : ℝ) / N) x₂)‖ ≤ B := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hNn : ‖(1 / (N : ℂ))‖ = 1 / (N : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [norm_mul, hNn]
    calc 1 / (N : ℝ) * ‖∑ k₁ ∈ range N,
          ((1 / (N : ℂ)) * ∑ k₂ ∈ range N, G ((k₁ : ℝ) / N) ((k₂ : ℝ) / N)
            - ∫ x₂ in (0 : ℝ)..1, G ((k₁ : ℝ) / N) x₂)‖
        ≤ 1 / (N : ℝ) * ∑ _k₁ ∈ range N, B := by
          gcongr
          exact norm_sum_le_of_le _ fun k _ ↦ hC _
      _ = B := by
          rw [sum_const, card_range, nsmul_eq_mul]
          field_simp
  have hdecomp : (1 / (N : ℂ)) ^ 2
        * ∑ k₁ ∈ range N, ∑ k₂ ∈ range N, G ((k₁ : ℝ) / N) ((k₂ : ℝ) / N)
        - ∫ x₂ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, G x₁ x₂
      = (1 / (N : ℂ)) * ∑ k₁ ∈ range N,
          ((1 / (N : ℂ)) * ∑ k₂ ∈ range N, G ((k₁ : ℝ) / N) ((k₂ : ℝ) / N)
            - ∫ x₂ in (0 : ℝ)..1, G ((k₁ : ℝ) / N) x₂)
        + ∫ x₂ in (0 : ℝ)..1, ((1 / (N : ℂ)) * ∑ k₁ ∈ range N, G ((k₁ : ℝ) / N) x₂
          - ∫ x₁ in (0 : ℝ)..1, G x₁ x₂) := by
    have e1 : ∑ k₁ ∈ range N,
          ((1 / (N : ℂ)) * ∑ k₂ ∈ range N, G ((k₁ : ℝ) / N) ((k₂ : ℝ) / N)
            - ∫ x₂ in (0 : ℝ)..1, G ((k₁ : ℝ) / N) x₂)
        = (1 / (N : ℂ)) * ∑ k₁ ∈ range N, ∑ k₂ ∈ range N, G ((k₁ : ℝ) / N) ((k₂ : ℝ) / N)
          - ∑ k₁ ∈ range N, ∫ x₂ in (0 : ℝ)..1, G ((k₁ : ℝ) / N) x₂ := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsplit, e1]
    ring
  rw [hdecomp]
  calc ‖_ + _‖ ≤ B + B := (norm_add_le _ _).trans (add_le_add hT1 hT2)
    _ = 4 * M / (Real.exp (2 * Real.pi * ρ * N) - 1) := by rw [hB]; ring

end DosProofs
