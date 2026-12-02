import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Rotations of the plane

The plane `ℝ²` of momenta is modelled by `ℂ` with its Euclidean norm. The rotation `Rot(φ)` of
the manuscript is multiplication by `exp(iφ)`.

Main result: `norm_sub_rot`, `‖z - Rot(φ) z‖ = 2 |sin(φ/2)| ‖z‖`.
-/

namespace WTruncation

open Complex

/-- `Rot(φ)`: the rotation of the plane `ℝ² ≅ ℂ` by the angle `φ`. -/
noncomputable def rot (φ : ℝ) (z : ℂ) : ℂ := exp (φ * I) * z

theorem rot_zero_angle (z : ℂ) : rot 0 z = z := by
  simp [rot]

theorem rot_add (φ : ℝ) (z w : ℂ) : rot φ (z + w) = rot φ z + rot φ w := by
  unfold rot; ring

theorem rot_sub (φ : ℝ) (z w : ℂ) : rot φ (z - w) = rot φ z - rot φ w := by
  unfold rot; ring

/-- `Rot(φ) Rot(ψ) = Rot(φ + ψ)`. -/
theorem rot_rot (φ ψ : ℝ) (z : ℂ) : rot φ (rot ψ z) = rot (φ + ψ) z := by
  unfold rot
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem rot_neg_rot (φ : ℝ) (z : ℂ) : rot (-φ) (rot φ z) = z := by
  rw [rot_rot, neg_add_cancel, rot_zero_angle]

theorem rot_rot_neg (φ : ℝ) (z : ℂ) : rot φ (rot (-φ) z) = z := by
  rw [rot_rot, add_neg_cancel, rot_zero_angle]

/-- A rotation preserves the Euclidean norm. -/
theorem norm_rot (φ : ℝ) (z : ℂ) : ‖rot φ z‖ = ‖z‖ := by
  unfold rot
  rw [Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- A rotation is an isometry of the plane. -/
theorem isometry_rot (φ : ℝ) : Isometry (rot φ) :=
  Isometry.of_dist_eq fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← rot_sub, norm_rot]

/-- `‖z - Rot(φ) z‖ = 2 |sin(φ/2)| ‖z‖`: the operator `I - Rot(φ)` multiplies every length by
`2 |sin(φ/2)|`. -/
theorem norm_sub_rot (φ : ℝ) (z : ℂ) : ‖z - rot φ z‖ = 2 * |Real.sin (φ / 2)| * ‖z‖ := by
  have h : z - rot φ z = -((exp (I * φ) - 1) * z) := by
    unfold rot
    rw [mul_comm (φ : ℂ) I]
    ring
  rw [h, norm_neg, Complex.norm_mul, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- `|sin((a - b)/2)| = |sin((b - a)/2)|`. -/
theorem abs_sin_half_sub_comm (a b : ℝ) :
    |Real.sin ((a - b) / 2)| = |Real.sin ((b - a) / 2)| := by
  rw [show (a - b) / 2 = -((b - a) / 2) by ring, Real.sin_neg, abs_neg]

/-- The distance of a point to a rotated set is the distance of the point rotated back to the
set. -/
theorem infDist_rot_image (φ : ℝ) (p : ℂ) (S : Set ℂ) :
    Metric.infDist p (rot φ '' S) = Metric.infDist (rot (-φ) p) S := by
  have h := Metric.infDist_image (isometry_rot φ) (x := rot (-φ) p) (t := S)
  rwa [rot_rot_neg] at h

end WTruncation
