import DosProofs.Refit
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Section S4: the transform of the Fang–Kaxiras functions does not decay exponentially

* `differentiable_of_fourier_decay`: if `f : ℝ² → ℂ` is continuous and integrable and its
  transform `ĥ(ξ) = (4π²)⁻¹ ∫ f(x) e^{-iξ·x} dx` satisfies `|ĥ(ξ)| ≤ C e^{-γ‖ξ‖}` for some
  `γ > 0`, then `f` is differentiable (Fourier inversion and differentiation under the integral).
* `FKParams.not_differentiableAt`: the Fang–Kaxiras function is not differentiable at `0`.
* `FKParams.not_fourier_decay`: hence the second supremum of Assumption 2.4 is infinite for
  every `γ₂ > 0`.
-/

namespace DosProofs

open Complex MeasureTheory Filter Topology FourierTransform Set
open scoped RealInnerProductSpace

/-! ### Exponential decay of the transform implies differentiability -/

theorem real_inner_eq_dot (v w : ℂ) : inner ℝ v w = dot v w := by
  rw [Complex.inner]; simp [dot, mul_re, conj_re, conj_im]; ring

/-- `(1 + t)⁴ e^{-ct} ≤ (max 1 (4/c))⁴` for `t ≥ 0`, `c > 0`. -/
theorem one_add_pow_four_mul_exp_le {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    (1 + t) ^ 4 * Real.exp (-(c * t)) ≤ (max 1 (4 / c)) ^ 4 := by
  have hm : 0 < max 1 (4 / c) := lt_max_of_lt_left one_pos
  have h1 : 1 + t ≤ max 1 (4 / c) * (1 + c * t / 4) := by
    have e1 : 1 ≤ max 1 (4 / c) := le_max_left _ _
    have e2 : 4 / c ≤ max 1 (4 / c) := le_max_right _ _
    have : max 1 (4 / c) * (c * t / 4) ≥ t := by
      calc max 1 (4 / c) * (c * t / 4) ≥ 4 / c * (c * t / 4) :=
            mul_le_mul_of_nonneg_right e2 (by positivity)
        _ = t := by field_simp
    nlinarith
  have h2 : (1 + c * t / 4) ^ 4 ≤ Real.exp (c * t) := by
    calc (1 + c * t / 4) ^ 4 ≤ Real.exp (c * t / 4) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (c * t / 4)]) 4
      _ = Real.exp (c * t) := by rw [← Real.exp_nat_mul]; ring_nf
  calc (1 + t) ^ 4 * Real.exp (-(c * t))
      ≤ (max 1 (4 / c) * (1 + c * t / 4)) ^ 4 * Real.exp (-(c * t)) := by
        gcongr
    _ = max 1 (4 / c) ^ 4 * ((1 + c * t / 4) ^ 4 * Real.exp (-(c * t))) := by ring
    _ ≤ max 1 (4 / c) ^ 4 * (Real.exp (c * t) * Real.exp (-(c * t))) := by gcongr
    _ = max 1 (4 / c) ^ 4 := by rw [← Real.exp_add]; simp

/-- `e^{-ct} ≤ M (1 + t)^{-3}` and `t e^{-ct} ≤ M (1 + t)^{-3}`. -/
theorem exp_le_rpow {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    (1 + t) * Real.exp (-(c * t)) ≤ (max 1 (4 / c)) ^ 4 * (1 + t) ^ (-(3 : ℝ)) := by
  have h := one_add_pow_four_mul_exp_le hc ht
  have hp : 0 < 1 + t := by linarith
  rw [Real.rpow_neg hp.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc (1 + t) * Real.exp (-(c * t)) * (1 + t) ^ 3 = (1 + t) ^ 4 * Real.exp (-(c * t)) := by ring
    _ ≤ _ := h

theorem integrable_of_le_exp {F : ℂ → ℂ} (hF : AEStronglyMeasurable F) {K c : ℝ} (hc : 0 < c)
    (hb : ∀ w, ‖F w‖ ≤ K * Real.exp (-(c * ‖w‖))) :
    Integrable F ∧ Integrable fun w ↦ ‖w‖ * ‖F w‖ := by
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hb 0); simpa using this
  have hr : (Module.finrank ℝ ℂ : ℝ) < 3 := by rw [Complex.finrank_real_complex]; norm_num
  have hg := (integrable_one_add_norm (μ := (volume : Measure ℂ)) hr).const_mul
    (K * (max 1 (4 / c)) ^ 4)
  have hle : ∀ w : ℂ, (1 + ‖w‖) * ‖F w‖ ≤ K * (max 1 (4 / c)) ^ 4 * (1 + ‖w‖) ^ (-(3 : ℝ)) :=
    fun w ↦ by
      calc (1 + ‖w‖) * ‖F w‖ ≤ (1 + ‖w‖) * (K * Real.exp (-(c * ‖w‖))) :=
            mul_le_mul_of_nonneg_left (hb w) (by positivity)
        _ = K * ((1 + ‖w‖) * Real.exp (-(c * ‖w‖))) := by ring
        _ ≤ K * ((max 1 (4 / c)) ^ 4 * (1 + ‖w‖) ^ (-(3 : ℝ))) :=
            mul_le_mul_of_nonneg_left (exp_le_rpow hc (norm_nonneg w)) hK
        _ = _ := by ring
  refine ⟨hg.mono' hF (Eventually.of_forall fun w ↦ ?_),
    hg.mono' (by fun_prop) (Eventually.of_forall fun w ↦ ?_)⟩
  · refine le_trans ?_ (hle w)
    nlinarith [norm_nonneg (F w), norm_nonneg w]
  · rw [norm_mul, norm_norm, norm_norm]
    refine le_trans ?_ (hle w)
    nlinarith [norm_nonneg (F w), norm_nonneg w]

theorem fourier_eq_integral_dot (f : ℂ → ℂ) (w : ℂ) :
    𝓕 f w = ∫ x, f x * exp (-(I * (dot ((2 * Real.pi : ℝ) * w) x : ℝ))) := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, real_inner_eq_dot]
  rw [mul_comm]
  congr 2
  simp only [dot, mul_re, mul_im, ofReal_re, ofReal_im]
  push_cast
  ring

/-- **Fourier inversion.** If `f` is continuous and integrable and its transform decays
exponentially, then `f` is differentiable. -/
theorem differentiable_of_fourier_decay {f : ℂ → ℂ} (hc : Continuous f) (hi : Integrable f)
    {γ C : ℝ} (hγ : 0 < γ)
    (hd : ∀ ξ : ℂ, ‖(1 / (4 * (Real.pi : ℂ) ^ 2)) * ∫ x, f x * exp (-(I * (dot ξ x : ℝ)))‖
      ≤ C * Real.exp (-(γ * ‖ξ‖))) :
    Differentiable ℝ f := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hF : ∀ w, ‖𝓕 f w‖ ≤ 4 * Real.pi ^ 2 * C * Real.exp (-((2 * Real.pi * γ) * ‖w‖)) := by
    intro w
    have h := hd (((2 * Real.pi : ℝ) : ℂ) * w)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
    rw [fourier_eq_integral_dot]
    have hn : ‖(1 / (4 * (Real.pi : ℂ) ^ 2))‖ = 1 / (4 * Real.pi ^ 2) := by
      rw [norm_div, norm_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hπ.le]
      norm_num
    rw [hn] at h
    have h4 : 0 < 4 * Real.pi ^ 2 := by positivity
    calc ‖∫ x, f x * exp (-(I * (dot ((2 * Real.pi : ℝ) * w) x : ℝ)))‖
        = 4 * Real.pi ^ 2 * (1 / (4 * Real.pi ^ 2)
            * ‖∫ x, f x * exp (-(I * (dot ((2 * Real.pi : ℝ) * w) x : ℝ)))‖) := by
          field_simp
      _ ≤ 4 * Real.pi ^ 2 * (C * Real.exp (-(γ * (2 * Real.pi * ‖w‖)))) :=
          mul_le_mul_of_nonneg_left h h4.le
      _ = _ := by ring_nf
  have hcF : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hi
  obtain ⟨hFi, hvFi⟩ := integrable_of_le_exp hcF.aestronglyMeasurable (by positivity) hF
  have hinv : 𝓕⁻ (𝓕 f) = f := hc.fourierInv_fourier_eq hi hFi
  have hdiff : Differentiable ℝ (𝓕 (𝓕 f)) := Real.differentiable_fourier hFi hvFi
  have : f = fun v ↦ 𝓕 (𝓕 f) (-v) := by
    funext v; rw [← hinv, Real.fourierInv_eq_fourier_neg, hinv]
  rw [this]
  exact fun v ↦ (hdiff (-v)).comp v differentiableAt_id.neg

/-! ### The functions of Fang and Kaxiras -/

/-- The parameters of the interlayer hopping functions of Fang and Kaxiras (Table
`tab:interParam`) and the lattice constant `a`. -/
structure FKParams where
  a : ℝ
  lam0 : ℝ
  ξ0 : ℝ
  κ0 : ℝ
  lam3 : ℝ
  ξ3 : ℝ
  x3 : ℝ
  lam6 : ℝ
  ξ6 : ℝ
  x6 : ℝ
  κ6 : ℝ
  a_pos : 0 < a
  ξ0_pos : 0 < ξ0
  ξ3_pos : 0 < ξ3
  ξ6_pos : 0 < ξ6

namespace FKParams

variable (P : FKParams)

/-- `V₀(r) = λ₀ e^{-ξ₀ r²} cos(κ₀ r)` -/
noncomputable def V0 (r : ℝ) : ℝ := P.lam0 * Real.exp (-(P.ξ0 * r ^ 2)) * Real.cos (P.κ0 * r)
/-- `V₃(r) = λ₃ r² e^{-ξ₃ (r - x₃)²}` -/
noncomputable def V3 (r : ℝ) : ℝ := P.lam3 * r ^ 2 * Real.exp (-(P.ξ3 * (r - P.x3) ^ 2))
/-- `V₆(r) = λ₆ e^{-ξ₆ (r - x₆)²} sin(κ₆ r)` -/
noncomputable def V6 (r : ℝ) : ℝ := P.lam6 * Real.exp (-(P.ξ6 * (r - P.x6) ^ 2)) * Real.sin (P.κ6 * r)

/-- The angular factor `[θ_n] = cos(n cos⁻¹(r̂·u)) + cos(n cos⁻¹(r̂·u'))`. -/
noncomputable def Θ (n : ℕ) (u u' x : ℂ) : ℝ := angular n u x + angular n u' x

/-- The interlayer hopping function of Fang and Kaxiras, `r = ‖x‖/a`. -/
noncomputable def hR (u u' x : ℂ) : ℝ :=
  P.V0 (‖x‖ / P.a) + P.V3 (‖x‖ / P.a) * Θ 3 u u' x + P.V6 (‖x‖ / P.a) * Θ 6 u u' x

noncomputable def h (u u' x : ℂ) : ℂ := (P.hR u u' x : ℂ)

theorem V3_zero : P.V3 0 = 0 := by simp [V3]
theorem V6_zero : P.V6 0 = 0 := by simp [V6]

theorem continuous_V0 : Continuous P.V0 := by unfold V0; fun_prop
theorem continuous_V3 : Continuous P.V3 := by unfold V3; fun_prop
theorem continuous_V6 : Continuous P.V6 := by unfold V6; fun_prop

theorem abs_angular_le (n : ℕ) (u x : ℂ) : |angular n u x| ≤ 1 := Real.abs_cos_le_one _

theorem abs_Θ_le (n : ℕ) (u u' x : ℂ) : |Θ n u u' x| ≤ 2 := by
  unfold Θ
  calc |angular n u x + angular n u' x| ≤ |angular n u x| + |angular n u' x| := abs_add_le _ _
    _ ≤ 1 + 1 := add_le_add (abs_angular_le n u x) (abs_angular_le n u' x)
    _ = 2 := by norm_num

theorem continuousAt_angular (n : ℕ) (u : ℂ) {x : ℂ} (hx : x ≠ 0) :
    ContinuousAt (angular n u) x := by
  have hn : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
  have h1 : ContinuousAt (fun y : ℂ ↦ y / ((‖y‖ : ℝ) : ℂ)) x :=
    continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt hn
  have h2 : Continuous fun z : ℂ ↦ dot z u := by unfold dot; fun_prop
  unfold angular
  exact Real.continuous_cos.continuousAt.comp ((continuousAt_const.mul
    (Real.continuous_arccos.continuousAt.comp (h2.continuousAt.comp h1))))

theorem continuous_hR (u u' : ℂ) : Continuous (P.hR u u') := by
  rw [continuous_iff_continuousAt]
  intro x
  have hr : Continuous fun y : ℂ ↦ ‖y‖ / P.a := by fun_prop
  by_cases hx : x = 0
  · subst hx
    have hb : ∀ n, IsBoundedUnder (· ≤ ·) (𝓝 (0 : ℂ)) (norm ∘ Θ n u u') := fun n ↦
      isBoundedUnder_of ⟨2, fun y ↦ by simpa [Real.norm_eq_abs] using abs_Θ_le n u u' y⟩
    have t3 : Tendsto (fun y : ℂ ↦ P.V3 (‖y‖ / P.a)) (𝓝 0) (𝓝 0) := by
      have := ((P.continuous_V3.comp hr).tendsto 0)
      simpa [V3_zero, Function.comp_def] using this
    have t6 : Tendsto (fun y : ℂ ↦ P.V6 (‖y‖ / P.a)) (𝓝 0) (𝓝 0) := by
      have := ((P.continuous_V6.comp hr).tendsto 0)
      simpa [V6_zero, Function.comp_def] using this
    have t0 : Tendsto (fun y : ℂ ↦ P.V0 (‖y‖ / P.a)) (𝓝 0) (𝓝 (P.V0 (‖(0 : ℂ)‖ / P.a))) :=
      (P.continuous_V0.comp hr).tendsto 0
    have := (t0.add (t3.zero_mul_isBoundedUnder_le (hb 3))).add
      (t6.zero_mul_isBoundedUnder_le (hb 6))
    have e : P.hR u u' 0 = P.V0 (‖(0 : ℂ)‖ / P.a) + 0 + 0 := by
      simp [hR, V3_zero, V6_zero]
    rw [ContinuousAt, e]
    exact this
  · unfold hR Θ
    have c0 := (P.continuous_V0.comp hr).continuousAt (x := x)
    have c3 := (P.continuous_V3.comp hr).continuousAt (x := x)
    have c6 := (P.continuous_V6.comp hr).continuousAt (x := x)
    exact (c0.add (c3.mul ((continuousAt_angular 3 u hx).add (continuousAt_angular 3 u' hx)))).add
      (c6.mul ((continuousAt_angular 6 u hx).add (continuousAt_angular 6 u' hx)))

theorem continuous_h (u u' : ℂ) : Continuous (P.h u u') :=
  Complex.continuous_ofReal.comp (P.continuous_hR u u')

/-! #### Gaussian decay, hence integrability -/

theorem gauss_shift_le {s : ℝ} (hs : 0 < s) (x0 r : ℝ) :
    Real.exp (-(s * (r - x0) ^ 2)) ≤ Real.exp (s * x0 ^ 2) * Real.exp (-(s / 2 * r ^ 2)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [sq_nonneg (r - 2 * x0)]

theorem gauss_le_exp_lin {s : ℝ} (hs : 0 < s) (a r : ℝ) :
    Real.exp (-(s * r ^ 2)) ≤ Real.exp (a ^ 2 / (4 * s)) * Real.exp (-(a * r)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h := sq_nonneg (2 * s * r - a)
  have : a * r - s * r ^ 2 ≤ a ^ 2 / (4 * s) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith

theorem sq_mul_gauss_le {s : ℝ} (hs : 0 < s) (r : ℝ) :
    r ^ 2 * Real.exp (-(s * r ^ 2)) ≤ 2 / s * Real.exp (-(s / 2 * r ^ 2)) := by
  have h1 : r ^ 2 ≤ 2 / s * Real.exp (s / 2 * r ^ 2) := by
    have := Real.add_one_le_exp (s / 2 * r ^ 2)
    calc r ^ 2 = 2 / s * (s / 2 * r ^ 2) := by field_simp
      _ ≤ 2 / s * Real.exp (s / 2 * r ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hA : r ^ 2 * Real.exp (-(s / 2 * r ^ 2)) ≤ 2 / s := by
    calc r ^ 2 * Real.exp (-(s / 2 * r ^ 2))
        ≤ 2 / s * Real.exp (s / 2 * r ^ 2) * Real.exp (-(s / 2 * r ^ 2)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 2 / s := by rw [mul_assoc, ← Real.exp_add]; simp
  calc r ^ 2 * Real.exp (-(s * r ^ 2))
      = r ^ 2 * Real.exp (-(s / 2 * r ^ 2)) * Real.exp (-(s / 2 * r ^ 2)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ 2 / s * Real.exp (-(s / 2 * r ^ 2)) :=
        mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le

theorem abs_hR_le (u u' : ℂ) : ∃ K, ∀ x, |P.hR u u' x| ≤ K * Real.exp (-(1 * ‖x‖)) := by
  have ha := P.a_pos
  have h0 := P.ξ0_pos
  have h3 := P.ξ3_pos
  have h6 := P.ξ6_pos
  refine ⟨|P.lam0| * Real.exp (P.a ^ 2 / (4 * P.ξ0))
    + 2 * (|P.lam3| * Real.exp (P.ξ3 * P.x3 ^ 2) * (2 / (P.ξ3 / 2))
        * Real.exp (P.a ^ 2 / (4 * (P.ξ3 / 2 / 2))))
    + 2 * (|P.lam6| * Real.exp (P.ξ6 * P.x6 ^ 2) * Real.exp (P.a ^ 2 / (4 * (P.ξ6 / 2)))),
    fun x ↦ ?_⟩
  set r := ‖x‖ / P.a with hr
  have hx : P.a * r = 1 * ‖x‖ := by rw [hr]; field_simp
  have b0 : |P.V0 r| ≤ |P.lam0| * Real.exp (P.a ^ 2 / (4 * P.ξ0)) * Real.exp (-(1 * ‖x‖)) := by
    unfold V0
    simp only [abs_mul, abs_of_pos (Real.exp_pos _), ← hx]
    calc _ ≤ |P.lam0| * Real.exp (-(P.ξ0 * r ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ ≤ |P.lam0| * (Real.exp (P.a ^ 2 / (4 * P.ξ0)) * Real.exp (-(P.a * r))) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (gauss_le_exp_lin h0 _ _) (abs_nonneg _)
      _ = _ := by ring
  have b3 : |P.V3 r| ≤ |P.lam3| * Real.exp (P.ξ3 * P.x3 ^ 2) * (2 / (P.ξ3 / 2))
      * Real.exp (P.a ^ 2 / (4 * (P.ξ3 / 2 / 2))) * Real.exp (-(1 * ‖x‖)) := by
    unfold V3
    simp only [abs_mul, abs_of_pos (Real.exp_pos _), abs_pow, sq_abs, ← hx]
    calc _ ≤ |P.lam3| * r ^ 2 * (Real.exp (P.ξ3 * P.x3 ^ 2) * Real.exp (-(P.ξ3 / 2 * r ^ 2))) :=
          mul_le_mul_of_nonneg_left (gauss_shift_le h3 _ _) (by positivity)
      _ = |P.lam3| * Real.exp (P.ξ3 * P.x3 ^ 2) * (r ^ 2 * Real.exp (-(P.ξ3 / 2 * r ^ 2))) := by
          ring
      _ ≤ |P.lam3| * Real.exp (P.ξ3 * P.x3 ^ 2)
            * (2 / (P.ξ3 / 2) * Real.exp (-(P.ξ3 / 2 / 2 * r ^ 2))) :=
          mul_le_mul_of_nonneg_left (sq_mul_gauss_le (by positivity) _) (by positivity)
      _ ≤ |P.lam3| * Real.exp (P.ξ3 * P.x3 ^ 2) * (2 / (P.ξ3 / 2)
            * (Real.exp (P.a ^ 2 / (4 * (P.ξ3 / 2 / 2))) * Real.exp (-(P.a * r)))) := by
          gcongr
          exact gauss_le_exp_lin (by positivity) _ _
      _ = _ := by ring
  have b6 : |P.V6 r| ≤ |P.lam6| * Real.exp (P.ξ6 * P.x6 ^ 2)
      * Real.exp (P.a ^ 2 / (4 * (P.ξ6 / 2))) * Real.exp (-(1 * ‖x‖)) := by
    unfold V6
    simp only [abs_mul, abs_of_pos (Real.exp_pos _), ← hx]
    calc _ ≤ |P.lam6| * Real.exp (-(P.ξ6 * (r - P.x6) ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ ≤ |P.lam6| * (Real.exp (P.ξ6 * P.x6 ^ 2) * Real.exp (-(P.ξ6 / 2 * r ^ 2))) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (gauss_shift_le h6 _ _) (abs_nonneg _)
      _ ≤ |P.lam6| * (Real.exp (P.ξ6 * P.x6 ^ 2)
            * (Real.exp (P.a ^ 2 / (4 * (P.ξ6 / 2))) * Real.exp (-(P.a * r)))) := by
          gcongr
          exact gauss_le_exp_lin (by positivity) _ _
      _ = _ := by ring
  have t3 := abs_Θ_le 3 u u' x
  have t6 := abs_Θ_le 6 u u' x
  unfold hR
  rw [← hr]
  calc |P.V0 r + P.V3 r * Θ 3 u u' x + P.V6 r * Θ 6 u u' x|
      ≤ |P.V0 r| + |P.V3 r| * 2 + |P.V6 r| * 2 := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_))
          ?_) <;> rw [abs_mul] <;> exact mul_le_mul_of_nonneg_left (by assumption) (abs_nonneg _)
    _ ≤ _ := by nlinarith [Real.exp_pos (-(1 * ‖x‖))]

theorem integrable_h (u u' : ℂ) : Integrable (P.h u u') := by
  obtain ⟨K, hK⟩ := P.abs_hR_le u u'
  exact (integrable_of_le_exp (P.continuous_h u u').aestronglyMeasurable one_pos
    fun x ↦ by rw [h, Complex.norm_real, Real.norm_eq_abs]; exact hK x).1

/-! #### Not differentiable at the origin -/

theorem angular_ofReal_mul (n : ℕ) (u : ℂ) {e : ℂ} (he : ‖e‖ = 1) {t : ℝ} (ht : 0 < t) :
    angular n u ((t : ℂ) * e) = angular n u e := by
  unfold angular
  congr 3
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, he, mul_one]
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp
  simp

theorem cos_six_mul_arccos_neg (d : ℝ) :
    Real.cos (((6 : ℕ) : ℝ) * Real.arccos (-d)) = Real.cos (((6 : ℕ) : ℝ) * Real.arccos d) := by
  rw [Real.arccos_neg, show ((6 : ℕ) : ℝ) * (Real.pi - Real.arccos d)
      = -(((6 : ℕ) : ℝ) * Real.arccos d - ((3 : ℕ) : ℝ) * (2 * Real.pi)) by push_cast; ring,
    Real.cos_neg, Real.cos_sub_nat_mul_two_pi]

theorem angular_six_neg (u e : ℂ) : angular 6 u (-e) = angular 6 u e := by
  unfold angular
  rw [norm_neg, neg_div, dot_neg_left, cos_six_mul_arccos_neg]

theorem Θ_six_neg (u u' e : ℂ) : Θ 6 u u' (-e) = Θ 6 u u' e := by
  simp only [Θ, angular_six_neg]

/-- The radial part along a ray, `W(r) = V₀(r) + V₃(r) c₃ + V₆(r) c₆`, has derivative
`λ₆ e^{-ξ₆ x₆²} κ₆ c₆` at `0`. -/
theorem hasDerivAt_W (c₃ c₆ : ℝ) :
    HasDerivAt (fun r ↦ P.V0 r + P.V3 r * c₃ + P.V6 r * c₆)
      (P.lam6 * Real.exp (-(P.ξ6 * P.x6 ^ 2)) * P.κ6 * c₆) 0 := by
  have d0 : HasDerivAt P.V0 0 0 := by
    unfold V0
    have := ((((hasDerivAt_id (0 : ℝ)).pow 2).const_mul P.ξ0).neg.exp.const_mul P.lam0).mul
      (((hasDerivAt_id (0 : ℝ)).const_mul P.κ0).cos)
    convert this using 1
    · funext r; simp
    · simp
  have d3 : HasDerivAt P.V3 0 0 := by
    unfold V3
    have := (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul P.lam3).mul
      (((((hasDerivAt_id (0 : ℝ)).sub_const P.x3).pow 2).const_mul P.ξ3).neg.exp)
    convert this using 1
    · funext r; simp
    · simp
  have d6 : HasDerivAt P.V6 (P.lam6 * Real.exp (-(P.ξ6 * P.x6 ^ 2)) * P.κ6) 0 := by
    unfold V6
    have := (((((hasDerivAt_id (0 : ℝ)).sub_const P.x6).pow 2).const_mul P.ξ6).neg.exp.const_mul
      P.lam6).mul (((hasDerivAt_id (0 : ℝ)).const_mul P.κ6).sin)
    convert this using 1
    · funext r; simp
    · simp
  convert (d0.add (d3.mul_const c₃)).add (d6.mul_const c₆) using 1
  ring

theorem hR_ofReal_mul (u u' : ℂ) {e : ℂ} (he : ‖e‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    P.hR u u' ((t : ℂ) * e)
      = P.V0 (t / P.a) + P.V3 (t / P.a) * Θ 3 u u' e + P.V6 (t / P.a) * Θ 6 u u' e := by
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0; simp [hR, V3_zero, V6_zero]
  · have hn : ‖(t : ℂ) * e‖ = t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, he, mul_one]
    simp only [hR, Θ, hn, angular_ofReal_mul _ _ he hpos]

/-- The derivative of `t ↦ h(t e)` from the right at `0`. -/
theorem hasDerivWithinAt_ray (u u' : ℂ) {e : ℂ} (he : ‖e‖ = 1) :
    HasDerivWithinAt (fun t : ℝ ↦ P.hR u u' ((t : ℂ) * e))
      (P.lam6 * Real.exp (-(P.ξ6 * P.x6 ^ 2)) * P.κ6 * Θ 6 u u' e / P.a) (Ici 0) 0 := by
  have hW := P.hasDerivAt_W (Θ 3 u u' e) (Θ 6 u u' e)
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / P.a) (1 / P.a) 0 := (hasDerivAt_id 0).div_const P.a
  have hW' : HasDerivAt (fun r ↦ P.V0 r + P.V3 r * Θ 3 u u' e + P.V6 r * Θ 6 u u' e)
      (P.lam6 * Real.exp (-(P.ξ6 * P.x6 ^ 2)) * P.κ6 * Θ 6 u u' e) (0 / P.a) := by
    rw [zero_div]; exact hW
  have hc' := (hW'.comp (0 : ℝ) hdiv).congr_deriv (show
    P.lam6 * Real.exp (-(P.ξ6 * P.x6 ^ 2)) * P.κ6 * Θ 6 u u' e * (1 / P.a)
      = P.lam6 * Real.exp (-(P.ξ6 * P.x6 ^ 2)) * P.κ6 * Θ 6 u u' e / P.a by ring)
  refine hc'.hasDerivWithinAt.congr (fun t ht ↦ P.hR_ofReal_mul u u' he ht) ?_
  exact P.hR_ofReal_mul u u' he le_rfl

/-- **The Fang–Kaxiras function is not differentiable at the origin** if `λ₆ κ₆ ≠ 0` and the
angular factor `[θ₆]` does not vanish in some direction `e`. -/
theorem not_differentiableAt (hlam : P.lam6 ≠ 0) (hκ : P.κ6 ≠ 0) {u u' e : ℂ} (he : ‖e‖ = 1)
    (hΘ : Θ 6 u u' e ≠ 0) : ¬ DifferentiableAt ℝ (P.h u u') 0 := by
  intro hd
  have hdR : DifferentiableAt ℝ (P.hR u u') 0 := by
    have := Complex.reCLM.differentiableAt.comp (0 : ℂ) hd
    convert this using 1
    funext x; simp [h]
  set L := fderiv ℝ (P.hR u u') 0
  have hL := hdR.hasFDerivAt
  have ray : ∀ v : ℂ, ‖v‖ = 1 →
      L v = P.lam6 * Real.exp (-(P.ξ6 * P.x6 ^ 2)) * P.κ6 * Θ 6 u u' v / P.a := by
    intro v hv
    have hf : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const v
    have hL' : HasFDerivAt (P.hR u u') L ((((0 : ℝ) : ℂ)) * v) := by simpa using hL
    have h1 := (hL'.comp_hasDerivAt (0 : ℝ) hf).hasDerivWithinAt (s := Ici 0)
    exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ h1 (P.hasDerivWithinAt_ray u u' hv)
  have h₁ := ray e he
  have h₂ := ray (-e) (by rw [norm_neg, he])
  rw [map_neg, Θ_six_neg, h₁] at h₂
  have hz : P.lam6 * Real.exp (-(P.ξ6 * P.x6 ^ 2)) * P.κ6 * Θ 6 u u' e / P.a = 0 := by linarith
  have ha := P.a_pos.ne'
  have he' := (Real.exp_pos (-(P.ξ6 * P.x6 ^ 2))).ne'
  simp [hlam, hκ, hΘ, ha, he'] at hz

/-- For unit vectors with `|u·u'| > √3/2`, the angular factor `[θ₆]` is nonzero in the
direction `u` (this holds for the bond directions of the layers at the small twist angles of
the manuscript). -/
theorem Θ_six_ne_zero {u u' : ℂ} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (hd : √3 / 2 < |dot u u'|) : Θ 6 u u' u ≠ 0 := by
  have hdu : dot u u = 1 := by
    have := norm_sq_eq_re_im u; rw [hu] at this; simp only [dot]; nlinarith
  have hl : |dot u u'| ≤ 1 := by simpa [hu, hu'] using abs_dot_le u u'
  have key : ∀ d : ℝ, √3 / 2 < d → d ≤ 1 → -1 < Real.cos (((6 : ℕ) : ℝ) * Real.arccos d) := by
    intro d hd1 hd2
    have hs : √3 / 2 ≤ 1 := by
      rw [div_le_one (by norm_num)]
      calc √3 ≤ √4 := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs0 : -1 ≤ √3 / 2 := by have := Real.sqrt_nonneg 3; linarith
    have harc : Real.arccos d < Real.pi / 6 := by
      have := Real.strictAntiOn_arccos ⟨hs0, hs⟩ ⟨by linarith, hd2⟩ hd1
      rwa [← Real.cos_pi_div_six, Real.arccos_cos (by positivity)
        (by linarith [Real.pi_pos])] at this
    rw [← Real.cos_pi]
    push_cast
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity [Real.arccos_nonneg d]) le_rfl
      (by linarith)
  have hθ : -1 < angular 6 u' u := by
    unfold angular
    rw [hu, ofReal_one, div_one]
    rcases lt_abs.1 hd with h | h
    · exact key _ h (le_trans (le_abs_self _) hl)
    · rw [← neg_neg (dot u u'), cos_six_mul_arccos_neg]
      exact key _ h (le_trans (neg_le_abs _) hl)
  have h1 : angular 6 u u = 1 := by
    unfold angular
    rw [hu, ofReal_one, div_one, hdu, Real.arccos_one, mul_zero, Real.cos_zero]
  unfold Θ
  rw [h1]
  linarith

end FKParams

/-- **Section S4: the transform of the Fang–Kaxiras functions does not decay exponentially.**
If `λ₆ κ₆ ≠ 0` and `|u·u'| > √3/2`, then for no `γ₂ > 0` is
`sup_ξ |ĥ(ξ)| e^{γ₂‖ξ‖}` finite. -/
theorem FKParams.not_fourier_decay (P : FKParams) (hlam : P.lam6 ≠ 0) (hκ : P.κ6 ≠ 0)
    {u u' : ℂ} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (hd : √3 / 2 < |dot u u'|) :
    ¬ ∃ γ C : ℝ, 0 < γ ∧ ∀ ξ : ℂ,
      ‖(1 / (4 * (Real.pi : ℂ) ^ 2)) * ∫ x, P.h u u' x * exp (-(I * (dot ξ x : ℝ)))‖
        ≤ C * Real.exp (-(γ * ‖ξ‖)) := by
  rintro ⟨γ, C, hγ, hb⟩
  exact P.not_differentiableAt hlam hκ hu (FKParams.Θ_six_ne_zero hu hu' hd)
    (differentiable_of_fourier_decay (P.continuous_h u u') (P.integrable_h u u') hγ hb 0)

end DosProofs
