import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The bound `‖e^{itA₁} - e^{itA₂}‖ ≤ |t| ‖A₁ - A₂‖` for self-adjoint `A₁`, `A₂`

This is the bound used for the perturbation estimate (gaussPert) of the supplementary material.
It is stated in a unital C⋆-algebra `A`; the bounded operators on a Hilbert space are an example.

* `norm_exp_I_smul_sub_le`: `‖e^{i a₁} - e^{i a₂}‖ ≤ ‖a₁ - a₂‖`.
* `norm_exp_mul_I_smul_sub_le`: `‖e^{i t a₁} - e^{i t a₂}‖ ≤ |t| ‖a₁ - a₂‖` for real `t`.
-/

namespace DosProofs

open NormedSpace Complex Set

variable {A : Type*} [CStarAlgebra A]

/-- `e^{i b}` has norm-preserving multiplication for self-adjoint `b`. -/
theorem norm_exp_I_smul_mul {b : A} (hb : IsSelfAdjoint b) (x : A) :
    ‖exp (I • b) * x‖ = ‖x‖ :=
  CStarRing.norm_coe_unitary_mul (selfAdjoint.expUnitary ⟨b, hb⟩) x

theorem norm_mul_exp_I_smul {b : A} (hb : IsSelfAdjoint b) (x : A) :
    ‖x * exp (I • b)‖ = ‖x‖ :=
  CStarRing.norm_mul_coe_unitary x (selfAdjoint.expUnitary ⟨b, hb⟩)

/-- `‖e^{i a₁} - e^{i a₂}‖ ≤ ‖a₁ - a₂‖` for self-adjoint `a₁`, `a₂`. -/
theorem norm_exp_I_smul_sub_le {a₁ a₂ : A} (h₁ : IsSelfAdjoint a₁) (h₂ : IsSelfAdjoint a₂) :
    ‖exp (I • a₁) - exp (I • a₂)‖ ≤ ‖a₁ - a₂‖ := by
  -- the interpolation `g u = e^{u i a₁} e^{(1 - u) i a₂}`
  have hd1 : ∀ u : ℝ, HasDerivAt (fun v : ℝ ↦ exp (v • (I • a₁)))
      (exp (u • (I • a₁)) * (I • a₁)) u := fun u ↦ hasDerivAt_exp_smul_const (I • a₁) u
  have hd2 : ∀ u : ℝ, HasDerivAt (fun v : ℝ ↦ exp ((1 - v) • (I • a₂)))
      ((-1 : ℝ) • ((I • a₂) * exp ((1 - u) • (I • a₂)))) u := fun u ↦
    (hasDerivAt_exp_smul_const' (I • a₂) (1 - u)).scomp u ((hasDerivAt_id u).const_sub 1)
  have hd : ∀ u : ℝ, HasDerivAt (fun v : ℝ ↦ exp (v • (I • a₁)) * exp ((1 - v) • (I • a₂)))
      (exp (u • (I • a₁)) * (I • (a₁ - a₂)) * exp ((1 - u) • (I • a₂))) u := by
    intro u
    have := (hd1 u).mul (hd2 u)
    convert this using 1
    simp only [smul_sub, neg_smul, one_smul, mul_neg, mul_sub, sub_mul, mul_assoc]
    abel
  have hnorm : ∀ u : ℝ,
      ‖exp (u • (I • a₁)) * (I • (a₁ - a₂)) * exp ((1 - u) • (I • a₂))‖ = ‖a₁ - a₂‖ := by
    intro u
    have e1 : u • (I • a₁) = I • (u • a₁) := smul_comm _ _ _
    have e2 : (1 - u) • (I • a₂) = I • ((1 - u) • a₂) := smul_comm _ _ _
    have s1 : IsSelfAdjoint (u • a₁) := (IsSelfAdjoint.all u).smul h₁
    have s2 : IsSelfAdjoint ((1 - u) • a₂) := (IsSelfAdjoint.all (1 - u)).smul h₂
    rw [e1, e2, norm_mul_exp_I_smul s2, norm_exp_I_smul_mul s1, norm_smul, norm_I, one_mul]
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun v : ℝ ↦ exp (v • (I • a₁)) * exp ((1 - v) • (I • a₂)))
    (f' := fun u ↦ exp (u • (I • a₁)) * (I • (a₁ - a₂)) * exp ((1 - u) • (I • a₂)))
    (C := ‖a₁ - a₂‖) (fun u _ ↦ (hd u).hasDerivWithinAt) (fun u _ ↦ (hnorm u).le)
  simpa using key

/-- `‖e^{i t a₁} - e^{i t a₂}‖ ≤ |t| ‖a₁ - a₂‖` for self-adjoint `a₁`, `a₂` and real `t`. -/
theorem norm_exp_mul_I_smul_sub_le {a₁ a₂ : A} (h₁ : IsSelfAdjoint a₁) (h₂ : IsSelfAdjoint a₂)
    (t : ℝ) : ‖exp (I • (t • a₁)) - exp (I • (t • a₂))‖ ≤ |t| * ‖a₁ - a₂‖ := by
  have := norm_exp_I_smul_sub_le ((IsSelfAdjoint.all t).smul h₁) ((IsSelfAdjoint.all t).smul h₂)
  rwa [← smul_sub, norm_smul, Real.norm_eq_abs] at this

end DosProofs
