import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import DosProofs.Duhamel
import DosProofs.Assembly

/-!
# The perturbation bound for the Gaussian (equation (gaussPert) of the supplementary material)

For self-adjoint `a₁`, `a₂` in a unital C⋆-algebra (for example bounded self-adjoint operators on
a Hilbert space), `ε > 0` and real `E`,
`‖δ_ε(E - a₁) - δ_ε(E - a₂)‖ ≤ ‖a₁ - a₂‖ / (π ε²)`, where
`δ_ε(x) = e^{-x²/(2ε²)} / (ε √(2π))` and `δ_ε(E - a)` is defined by the continuous functional
calculus.

* `norm_cfc_fourier_sub_le`: the bound for any function `x ↦ ∫ w(t) e^{itx} dt`.
* `gauss_fourier`: the Fourier representation of `δ_ε(E - x)`.
* `integral_abs_mul_gauss_weight`: `∫ |t| ‖w(t)‖ dt = 1/(π ε²)` for its weight.
* `gauss_perturbation`: the bound (gaussPert).
* `gauss_perturbation_inner`: the same bound for `⟨v, · v⟩` with `‖v‖ ≤ 1` on a Hilbert space,
  in particular for every diagonal entry.
* `errorTau_first`: the first inequality of Lemma 2.3. The functional `𝒯_N` is a sum of
  diagonal entries with nonnegative weights of total at most `1`; here the sample points and
  orbitals are an arbitrary finite index set, with one pair of operators and one vector for each.
-/

namespace DosProofs

open MeasureTheory Complex NormedSpace Set

variable {A : Type*} [CStarAlgebra A]

/-- The Gaussian `δ_ε`. -/
noncomputable def gauss (ε x : ℝ) : ℝ := 1 / (ε * √(2 * Real.pi)) * Real.exp (-x ^ 2 / (2 * ε ^ 2))

theorem norm_exp_I_smul_le_one {b : A} (hb : IsSelfAdjoint b) : ‖exp (I • b)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim (exp (I • b)) 0, norm_zero]; exact zero_le_one
  · exact (CStarRing.norm_coe_unitary (selfAdjoint.expUnitary ⟨b, hb⟩)).le

/-- The functional calculus of `z ↦ e^{itz}` at a self-adjoint element is `e^{ita}`. -/
theorem cfc_cexp_I_mul {a : A} (ha : IsSelfAdjoint a) (t : ℝ) :
    cfc (fun z : ℂ ↦ cexp (I * t * z)) a = exp (I • (t • a)) := by
  have hn : IsStarNormal ((I * (t : ℂ)) • a) := by
    have : (I * (t : ℂ)) • a = I • (t • a) := by rw [mul_smul, Complex.coe_smul]
    rw [this]
    exact skewAdjoint.isStarNormal_of_mem
      (((IsSelfAdjoint.all t).smul ha).smul_mem_skewAdjoint conj_I)
  have h : (fun z : ℂ ↦ cexp (I * t * z)) = fun z : ℂ ↦ cexp ((I * (t : ℂ)) • z) := by
    funext z; rw [smul_eq_mul]
  rw [h, cfc_comp_smul (I * (t : ℂ)) cexp a, CFC.complex_exp_eq_normedSpace_exp hn, mul_smul,
    Complex.coe_smul]

/-- For `f(x) = ∫ w(t) e^{itx} dt` and self-adjoint `a₁`, `a₂`:
`‖f(a₁) - f(a₂)‖ ≤ (∫ |t| ‖w(t)‖ dt) ‖a₁ - a₂‖`. -/
theorem norm_cfc_fourier_sub_le {a₁ a₂ : A} (h₁ : IsSelfAdjoint a₁) (h₂ : IsSelfAdjoint a₂)
    (w : ℝ → ℂ) (hw : Continuous w) (hwi : Integrable w)
    (hwt : Integrable fun t : ℝ ↦ |t| * ‖w t‖) :
    ‖cfc (fun z : ℂ ↦ ∫ t : ℝ, w t * cexp (I * t * z)) a₁
        - cfc (fun z : ℂ ↦ ∫ t : ℝ, w t * cexp (I * t * z)) a₂‖
      ≤ (∫ t : ℝ, |t| * ‖w t‖) * ‖a₁ - a₂‖ := by
  have hcont : ∀ a : A, Continuous fun t : ℝ ↦ w t • exp (I • (t • a)) := by
    intro a
    let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
    exact hw.smul (NormedSpace.exp_continuous.comp
      (continuous_const.smul (continuous_id.smul continuous_const)))
  have hint : ∀ a : A, IsSelfAdjoint a → Integrable fun t : ℝ ↦ w t • exp (I • (t • a)) := by
    intro a ha
    refine Integrable.mono' hwi.norm (hcont a).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (norm_exp_I_smul_le_one ((IsSelfAdjoint.all t).smul ha))
  have hrep : ∀ a : A, IsSelfAdjoint a →
      cfc (fun z : ℂ ↦ ∫ t : ℝ, w t * cexp (I * t * z)) a = ∫ t : ℝ, w t • exp (I • (t • a)) := by
    intro a ha
    have hf : ContinuousOn (Function.uncurry fun (t : ℝ) (z : ℂ) ↦ w t * cexp (I * t * z))
        (univ ×ˢ spectrum ℂ a) := by
      have : Continuous fun p : ℝ × ℂ ↦ w p.1 * cexp (I * p.1 * p.2) := by fun_prop
      exact this.continuousOn
    have hbound : ∀ᵐ t : ℝ, ∀ z ∈ spectrum ℂ a, ‖w t * cexp (I * t * z)‖ ≤ ‖w t‖ := by
      refine ae_of_all _ fun t z hz ↦ ?_
      have hz' : z = (z.re : ℂ) := ha.mem_spectrum_eq_re hz
      have he : I * (t : ℂ) * z = ((t * z.re : ℝ) : ℂ) * I := by
        rw [hz']; push_cast; simp only [ofReal_re]; ring
      rw [Complex.norm_mul, he, norm_exp_ofReal_mul_I, mul_one]
    rw [cfc_integral (fun (t : ℝ) (z : ℂ) ↦ w t * cexp (I * t * z)) (fun t ↦ ‖w t‖) a hf hbound
      hwi.norm.hasFiniteIntegral ha.isStarNormal]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only []
    rw [cfc_const_mul (w t) (fun z : ℂ ↦ cexp (I * t * z)) a, cfc_cexp_I_mul ha]
  rw [hrep a₁ h₁, hrep a₂ h₂, ← integral_sub (hint a₁ h₁) (hint a₂ h₂)]
  calc ‖∫ t : ℝ, (w t • exp (I • (t • a₁)) - w t • exp (I • (t • a₂)))‖
      ≤ ∫ t : ℝ, |t| * ‖w t‖ * ‖a₁ - a₂‖ := by
        refine norm_integral_le_of_norm_le (hwt.mul_const _) (ae_of_all _ fun t ↦ ?_)
        rw [← smul_sub, norm_smul]
        calc ‖w t‖ * ‖exp (I • (t • a₁)) - exp (I • (t • a₂))‖
            ≤ ‖w t‖ * (|t| * ‖a₁ - a₂‖) :=
              mul_le_mul_of_nonneg_left (norm_exp_mul_I_smul_sub_le h₁ h₂ t) (norm_nonneg _)
          _ = |t| * ‖w t‖ * ‖a₁ - a₂‖ := by ring
    _ = (∫ t : ℝ, |t| * ‖w t‖) * ‖a₁ - a₂‖ := integral_mul_const _ _

/-- The weight of the Fourier representation of `x ↦ δ_ε(E - x)`. -/
noncomputable def gaussWeight (ε E : ℝ) (t : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℝ) * (cexp (-((ε ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) * cexp (-(I * t * E)))

theorem norm_gaussWeight (ε E t : ℝ) :
    ‖gaussWeight ε E t‖ = 1 / (2 * Real.pi) * Real.exp (-(ε ^ 2 / 2) * t ^ 2) := by
  have h0 : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  have he : -(I * (t : ℂ) * (E : ℂ)) = ((-(t * E) : ℝ) : ℂ) * I := by push_cast; ring
  have hr : -((ε ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 = ((-(ε ^ 2 / 2) * t ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [gaussWeight, Complex.norm_mul, Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg h0,
    he, norm_exp_ofReal_mul_I, mul_one, hr, Complex.norm_exp, ofReal_re]

/-- The Fourier representation `δ_ε(E - x) = ∫ w(t) e^{itx} dt`. -/
theorem gauss_fourier {ε : ℝ} (hε : 0 < ε) (E x : ℝ) :
    ∫ t : ℝ, gaussWeight ε E t * cexp (I * t * x) = (gauss ε (E - x) : ℂ) := by
  have hb : 0 < (((ε ^ 2 / 2 : ℝ) : ℂ)).re := by rw [ofReal_re]; positivity
  have key := fourierIntegral_gaussian hb ((x - E : ℝ) : ℂ)
  have hint : ∀ t : ℝ, gaussWeight ε E t * cexp (I * t * x)
      = ((1 / (2 * Real.pi) : ℝ) : ℂ) * (cexp (I * ((x - E : ℝ) : ℂ) * t)
        * cexp (-((ε ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)) := by
    intro t
    have hexp : cexp (-((ε ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) * cexp (-(I * t * E)) * cexp (I * t * x)
        = cexp (I * ((x - E : ℝ) : ℂ) * t) * cexp (-((ε ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [gaussWeight, mul_assoc, hexp]
  simp_rw [hint]
  rw [integral_const_mul, key]
  have hpow : ((Real.pi : ℂ) / ((ε ^ 2 / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((√(2 * Real.pi) / ε : ℝ) : ℂ) := by
    have h1 : (Real.pi : ℂ) / ((ε ^ 2 / 2 : ℝ) : ℂ) = ((Real.pi / (ε ^ 2 / 2) : ℝ) : ℂ) := by
      push_cast; ring
    have h2 : (0 : ℝ) ≤ Real.pi / (ε ^ 2 / 2) := by positivity
    have h3 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h3, ← Complex.ofReal_cpow h2, ← Real.sqrt_eq_rpow]
    congr 1
    have : Real.pi / (ε ^ 2 / 2) = 2 * Real.pi / ε ^ 2 := by field_simp
    rw [this, Real.sqrt_div (by positivity), Real.sqrt_sq hε.le]
  have hexp : cexp (-(((x - E : ℝ) : ℂ)) ^ 2 / (4 * ((ε ^ 2 / 2 : ℝ) : ℂ)))
      = ((Real.exp (-(E - x) ^ 2 / (2 * ε ^ 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    field_simp
    ring
  rw [hpow, hexp, gauss]
  have hsq : √(2 * Real.pi) * √(2 * Real.pi) = 2 * Real.pi := Real.mul_self_sqrt (by positivity)
  have hsqpos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [← mul_assoc]
  congr 1
  field_simp
  linarith [hsq]

/-- `∫ |t| e^{-b t²} dt = 1/b` for `b > 0`. -/
theorem integral_abs_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ t : ℝ, |t| * Real.exp (-b * t ^ 2) = 1 / b := by
  have h1 : ∫ t : ℝ, |t| * Real.exp (-b * t ^ 2) = 2 * ∫ t in Ioi (0 : ℝ), t * Real.exp (-b * t ^ 2) := by
    have := integral_comp_abs (f := fun r : ℝ ↦ r * Real.exp (-b * r ^ 2))
    simpa [sq_abs] using this
  have h2 : ((∫ t in Ioi (0 : ℝ), t * Real.exp (-b * t ^ 2) : ℝ) : ℂ) = (2 * (b : ℂ))⁻¹ := by
    rw [← integral_complex_ofReal]
    have := integral_mul_cexp_neg_mul_sq (b := (b : ℂ)) (by rwa [ofReal_re])
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only []
    push_cast
    ring_nf
  have h3 : ∫ t in Ioi (0 : ℝ), t * Real.exp (-b * t ^ 2) = (2 * b)⁻¹ := by
    have : ((∫ t in Ioi (0 : ℝ), t * Real.exp (-b * t ^ 2) : ℝ) : ℂ) = (((2 * b)⁻¹ : ℝ) : ℂ) := by
      rw [h2]; push_cast; ring
    exact_mod_cast this
  rw [h1, h3]
  field_simp

theorem integrable_abs_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable fun t : ℝ ↦ |t| * Real.exp (-b * t ^ 2) := by
  have h := integrable_mul_exp_neg_mul_sq hb
  refine (h.norm).congr (ae_of_all _ fun t ↦ ?_)
  simp only []
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- `∫ |t| ‖w(t)‖ dt = 1/(π ε²)` for the weight of the Gaussian. -/
theorem integral_abs_mul_gaussWeight {ε : ℝ} (hε : 0 < ε) (E : ℝ) :
    ∫ t : ℝ, |t| * ‖gaussWeight ε E t‖ = 1 / (Real.pi * ε ^ 2) := by
  have hb : 0 < ε ^ 2 / 2 := by positivity
  have : ∀ t : ℝ, |t| * ‖gaussWeight ε E t‖
      = 1 / (2 * Real.pi) * (|t| * Real.exp (-(ε ^ 2 / 2) * t ^ 2)) := by
    intro t; rw [norm_gaussWeight]; ring
  simp_rw [this]
  rw [integral_const_mul, integral_abs_mul_exp_neg_mul_sq hb]
  field_simp

theorem continuous_gaussWeight (ε E : ℝ) : Continuous (gaussWeight ε E) := by
  unfold gaussWeight
  fun_prop

theorem integrable_gaussWeight {ε : ℝ} (hε : 0 < ε) (E : ℝ) : Integrable (gaussWeight ε E) := by
  have hb : 0 < ε ^ 2 / 2 := by positivity
  have h := (integrable_exp_neg_mul_sq hb).const_mul (1 / (2 * Real.pi))
  refine Integrable.mono' h (continuous_gaussWeight ε E).aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  rw [norm_gaussWeight]

theorem integrable_abs_mul_gaussWeight {ε : ℝ} (hε : 0 < ε) (E : ℝ) :
    Integrable fun t : ℝ ↦ |t| * ‖gaussWeight ε E t‖ := by
  have hb : 0 < ε ^ 2 / 2 := by positivity
  have h := (integrable_abs_mul_exp_neg_mul_sq hb).const_mul (1 / (2 * Real.pi))
  refine h.congr (ae_of_all _ fun t ↦ ?_)
  simp only []
  rw [norm_gaussWeight]; ring

/-- **Equation (gaussPert).** For self-adjoint `a₁`, `a₂`, `ε > 0` and real `E`:
`‖δ_ε(E - a₁) - δ_ε(E - a₂)‖ ≤ ‖a₁ - a₂‖ / (π ε²)`. -/
theorem gauss_perturbation {a₁ a₂ : A} (h₁ : IsSelfAdjoint a₁) (h₂ : IsSelfAdjoint a₂) {ε : ℝ}
    (hε : 0 < ε) (E : ℝ) :
    ‖cfc (fun x : ℝ ↦ gauss ε (E - x)) a₁ - cfc (fun x : ℝ ↦ gauss ε (E - x)) a₂‖
      ≤ ‖a₁ - a₂‖ / (Real.pi * ε ^ 2) := by
  have hrep : ∀ a : A, IsSelfAdjoint a → cfc (fun x : ℝ ↦ gauss ε (E - x)) a
      = cfc (fun z : ℂ ↦ ∫ t : ℝ, gaussWeight ε E t * cexp (I * t * z)) a := by
    intro a ha
    rw [cfc_real_eq_complex (fun x : ℝ ↦ gauss ε (E - x)) ha]
    refine cfc_congr fun z hz ↦ ?_
    have hz' : z = (z.re : ℂ) := ha.mem_spectrum_eq_re hz
    rw [hz', gauss_fourier hε E z.re, ofReal_re]
  rw [hrep a₁ h₁, hrep a₂ h₂]
  have := norm_cfc_fourier_sub_le h₁ h₂ (gaussWeight ε E) (continuous_gaussWeight ε E)
    (integrable_gaussWeight hε E) (integrable_abs_mul_gaussWeight hε E)
  rw [integral_abs_mul_gaussWeight hε E] at this
  calc _ ≤ 1 / (Real.pi * ε ^ 2) * ‖a₁ - a₂‖ := this
    _ = ‖a₁ - a₂‖ / (Real.pi * ε ^ 2) := by ring

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bound (gaussPert) for `⟨v, · v⟩` with `‖v‖ ≤ 1`, in particular for diagonal entries. -/
theorem gauss_perturbation_inner {A₁ A₂ : H →L[ℂ] H} (h₁ : IsSelfAdjoint A₁)
    (h₂ : IsSelfAdjoint A₂) {ε : ℝ} (hε : 0 < ε) (E : ℝ) (v : H) (hv : ‖v‖ ≤ 1) :
    ‖inner ℂ v (cfc (fun x : ℝ ↦ gauss ε (E - x)) A₁ v)
        - inner ℂ v (cfc (fun x : ℝ ↦ gauss ε (E - x)) A₂ v)‖
      ≤ ‖A₁ - A₂‖ / (Real.pi * ε ^ 2) := by
  rw [← inner_sub_right, ← sub_apply]
  have hvv : ‖v‖ * ‖v‖ ≤ 1 := by nlinarith [norm_nonneg v]
  calc ‖inner ℂ v ((cfc (fun x : ℝ ↦ gauss ε (E - x)) A₁
          - cfc (fun x : ℝ ↦ gauss ε (E - x)) A₂) v)‖
      ≤ ‖v‖ * ‖(cfc (fun x : ℝ ↦ gauss ε (E - x)) A₁
          - cfc (fun x : ℝ ↦ gauss ε (E - x)) A₂) v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖cfc (fun x : ℝ ↦ gauss ε (E - x)) A₁
          - cfc (fun x : ℝ ↦ gauss ε (E - x)) A₂‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖cfc (fun x : ℝ ↦ gauss ε (E - x)) A₁
          - cfc (fun x : ℝ ↦ gauss ε (E - x)) A₂‖ * (‖v‖ * ‖v‖) := by ring
    _ ≤ ‖cfc (fun x : ℝ ↦ gauss ε (E - x)) A₁
          - cfc (fun x : ℝ ↦ gauss ε (E - x)) A₂‖ * 1 :=
        mul_le_mul_of_nonneg_left hvv (norm_nonneg _)
    _ ≤ ‖A₁ - A₂‖ / (Real.pi * ε ^ 2) := by
        rw [mul_one]; exact gauss_perturbation h₁ h₂ hε E

/-- **First inequality of Lemma 2.3.** A sum of diagonal entries of
`δ_ε(E - A₁ i) - δ_ε(E - A₂ i)` with nonnegative weights of total at most `1` is at most
`η / (π ε²)` if `‖A₁ i - A₂ i‖ ≤ η` for all `i`. -/
theorem errorTau_first {ι : Type*} (s : Finset ι) (wt : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ wt i)
    (hsum : ∑ i ∈ s, wt i ≤ 1) (A₁ A₂ : ι → H →L[ℂ] H) (h₁ : ∀ i, IsSelfAdjoint (A₁ i))
    (h₂ : ∀ i, IsSelfAdjoint (A₂ i)) (v : ι → H) (hv : ∀ i, ‖v i‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (E : ℝ) {η : ℝ} (hη0 : 0 ≤ η) (hη : ∀ i ∈ s, ‖A₁ i - A₂ i‖ ≤ η) :
    ‖∑ i ∈ s, (wt i : ℂ) * inner ℂ (v i) (cfc (fun x : ℝ ↦ gauss ε (E - x)) (A₁ i) (v i))
        - ∑ i ∈ s, (wt i : ℂ) * inner ℂ (v i) (cfc (fun x : ℝ ↦ gauss ε (E - x)) (A₂ i) (v i))‖
      ≤ η / (Real.pi * ε ^ 2) := by
  have hpos : 0 < Real.pi * ε ^ 2 := by positivity
  refine weighted_sum_sub_le s wt _ _ _ hw hsum (div_nonneg hη0 hpos.le) fun i hi ↦ ?_
  exact (gauss_perturbation_inner (h₁ i) (h₂ i) hε E (v i) (hv i)).trans
    (div_le_div_of_nonneg_right (hη i hi) hpos.le)

end Hilbert

end DosProofs
