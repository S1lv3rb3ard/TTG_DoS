import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.ODE.Gronwall
import DosProofs.MatrixOp
import DosProofs.UnitaryCovariance
import DosProofs.GaussPert
import DosProofs.TrapezoidAnalytic

/-!
# Analytic families of bounded operators and the Gaussian of a non-self-adjoint operator

This file contains the operator part of Lemma S2.7 of the supplementary material (the function
`q ↦ [δ_ε(E - Ĥ_q)]_{(0,jα)}^{(0,jα)}` extends analytically to a strip).

* `norm_deriv_le_of_ball`, `norm_taylor_one_le`: Cauchy estimates for a function that is
  holomorphic and bounded by `B` on a disk of radius `r`: `‖φ'‖ ≤ 2B/r` on the disk of radius
  `r/2` and `‖φ(w₀ + h) - φ(w₀) - h φ'(w₀)‖ ≤ 8B‖h‖²/r²` for `‖h‖ < r/4`.
* `hasDerivAt_opOfEntries`: a matrix whose entries are holomorphic on a disk and bounded there by
  a matrix with absolute row and column sums at most `C` defines a family of bounded operators
  that is differentiable in the operator norm at the center.
* `StripFamily T ρ C`: a family `T w` of bounded operators that is holomorphic for `|Im w| < ρ`,
  bounded by `C` there, and self-adjoint for real `w`.
  `StripFamily.norm_sub_re_le`: `‖T w - T (Re w)‖ ≤ (2C/ρ) |Im w|` for `|Im w| < ρ/2`
  (this is the bound `‖Δ_{iζ} Ĥ_q‖ ≤ C_j ‖ζ‖` of the proof of Lemma S2.7).
* `norm_exp_I_smul_add_le`: `‖e^{it(a + d)}‖ ≤ e^{|t| ‖d‖}` for self-adjoint `a`.
* `gaussEntry ε E T u v = ∫ w(t) ⟨u, e^{itT} v⟩ dt`: for self-adjoint `T` this is
  `⟨u, δ_ε(E - T) v⟩` (`gaussEntry_eq_cfc`); for `T = T₀ + D` with `T₀` self-adjoint and
  `‖D‖ ≤ η` it is bounded by `2 e^{η²/(2ε²)} / (ε √(2π)) ‖u‖ ‖v‖` (`norm_gaussEntry_le`).
* `differentiableOn_integral_of_dominated`: an integral of holomorphic functions with an
  integrable bound is holomorphic.
* `StripFamily.stripPeriodic_gaussEntry`: **Lemma S2.7 and Corollaries S2.1, S2.2, operator
  form.** If moreover `T (w + 1)` is unitarily equivalent to `T w` by a unitary that maps `u` to
  a multiple of `u`, then `w ↦ gaussEntry ε E (T w) u u` is `1`-periodic, holomorphic and bounded
  by `2 e^{1/2} / (ε √(2π))` in the strip `|Im w| ≤ ρ_g`, for every `ρ_g < ρ/2` with
  `(2C/ρ) ρ_g ≤ ε`.
-/

namespace DosProofs

open MeasureTheory Complex NormedSpace Set Metric Filter Topology ComplexConjugate

section cauchy

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Cauchy estimate: a function that is holomorphic and bounded by `B` on the disk of radius `r`
about `w₀` has `‖φ'‖ ≤ 2B/r` on the disk of radius `r/2`. -/
theorem norm_deriv_le_of_ball {φ : ℂ → F} {w₀ : ℂ} {r B : ℝ} (hr : 0 < r)
    (hφ : DifferentiableOn ℂ φ (ball w₀ r)) (hB : ∀ z ∈ ball w₀ r, ‖φ z‖ ≤ B) {w : ℂ}
    (hw : w ∈ ball w₀ (r / 2)) : ‖deriv φ w‖ ≤ 2 * B / r := by
  have hsub : closedBall w (r / 2) ⊆ ball w₀ r := by
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball] at hw ⊢
    calc dist z w₀ ≤ dist z w + dist w w₀ := dist_triangle _ _ _
      _ < r / 2 + r / 2 := add_lt_add_of_le_of_lt hz hw
      _ = r := by ring
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
    (hφ.diffContOnCl_ball hsub) fun z hz ↦ hB z (hsub (sphere_subset_closedBall hz))
  calc ‖deriv φ w‖ ≤ B / (r / 2) := h
    _ = 2 * B / r := by field_simp

/-- Second order Cauchy estimate: `‖φ(w₀ + h) - φ(w₀) - h φ'(w₀)‖ ≤ 8B‖h‖²/r²` for
`‖h‖ < r/4`. -/
theorem norm_taylor_one_le {φ : ℂ → F} {w₀ : ℂ} {r B : ℝ} (hr : 0 < r)
    (hφ : DifferentiableOn ℂ φ (ball w₀ r)) (hB : ∀ z ∈ ball w₀ r, ‖φ z‖ ≤ B) {h : ℂ}
    (hh : ‖h‖ < r / 4) :
    ‖φ (w₀ + h) - φ w₀ - h • deriv φ w₀‖ ≤ 8 * B / r ^ 2 * ‖h‖ ^ 2 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB w₀ (mem_ball_self hr))
  have hr2 : 0 < r / 2 := half_pos hr
  have hsub2 : ball w₀ (r / 2) ⊆ ball w₀ r := ball_subset_ball (by linarith)
  have hsub4 : ball w₀ (r / 2 / 2) ⊆ ball w₀ (r / 2) := ball_subset_ball (by linarith)
  -- the derivative is holomorphic, and bounded on the disk of radius `r/2`
  have hd : DifferentiableOn ℂ (deriv φ) (ball w₀ r) := hφ.deriv isOpen_ball
  have hd1 : ∀ z ∈ ball w₀ (r / 2), ‖deriv φ z‖ ≤ 2 * B / r := fun z hz ↦
    norm_deriv_le_of_ball hr hφ hB hz
  -- the second derivative is bounded on the disk of radius `r/4`
  have hd2 : ∀ z ∈ ball w₀ (r / 2 / 2), ‖deriv (deriv φ) z‖ ≤ 8 * B / r ^ 2 := by
    intro z hz
    have := norm_deriv_le_of_ball hr2 (hd.mono hsub2) hd1 hz
    calc ‖deriv (deriv φ) z‖ ≤ 2 * (2 * B / r) / (r / 2) := this
      _ = 8 * B / r ^ 2 := by field_simp; ring
  have hdiffat : ∀ z ∈ ball w₀ r, DifferentiableAt ℂ φ z := fun z hz ↦
    (hφ z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have hddiffat : ∀ z ∈ ball w₀ r, DifferentiableAt ℂ (deriv φ) z := fun z hz ↦
    (hd z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have hcl : closedBall w₀ ‖h‖ ⊆ ball w₀ (r / 2 / 2) :=
    closedBall_subset_ball (by linarith)
  -- first mean value inequality: the derivative is Lipschitz
  have hlip : ∀ z ∈ closedBall w₀ ‖h‖, ‖deriv φ z - deriv φ w₀‖ ≤ 8 * B / r ^ 2 * ‖h‖ := by
    intro z hz
    have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv φ)
      (s := ball w₀ (r / 2 / 2)) (C := 8 * B / r ^ 2)
      (fun x hx ↦ hddiffat x (hsub2 (hsub4 hx))) hd2 (convex_ball _ _)
      (mem_ball_self (by linarith)) (hcl hz)
    have h2 : ‖z - w₀‖ ≤ ‖h‖ := by rw [← dist_eq_norm]; exact mem_closedBall.mp hz
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  -- second mean value inequality
  have hder : ∀ z ∈ closedBall w₀ ‖h‖,
      HasDerivWithinAt (fun z ↦ φ z - (z - w₀) • deriv φ w₀) (deriv φ z - deriv φ w₀)
        (closedBall w₀ ‖h‖) z := by
    intro z hz
    have h1 : HasDerivAt φ (deriv φ z) z := (hdiffat z (hsub2 (hsub4 (hcl hz)))).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ ↦ (z - w₀) • deriv φ w₀) ((1 : ℂ) • deriv φ w₀) z :=
      ((hasDerivAt_id z).sub_const w₀).smul_const _
    have h3 := h1.sub h2
    rw [one_smul] at h3
    exact h3.hasDerivWithinAt
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hlip
    (convex_closedBall _ _) (mem_closedBall_self (norm_nonneg h))
    (show w₀ + h ∈ closedBall w₀ ‖h‖ by simp [mem_closedBall, dist_eq_norm])
  have e : φ (w₀ + h) - (w₀ + h - w₀) • deriv φ w₀ - (φ w₀ - (w₀ - w₀) • deriv φ w₀)
      = φ (w₀ + h) - φ w₀ - h • deriv φ w₀ := by
    simp only [add_sub_cancel_left, sub_self, zero_smul, sub_zero]
    abel
  rw [e] at key
  calc _ ≤ 8 * B / r ^ 2 * ‖h‖ * ‖w₀ + h - w₀‖ := key
    _ = 8 * B / r ^ 2 * ‖h‖ ^ 2 := by rw [add_sub_cancel_left]; ring

end cauchy

section entries

variable {X : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Operator-norm differentiability from the entries.** If the entries `a w x y` are
holomorphic for `w` in the disk of radius `r` about `w₀` and bounded there by `Bm x y`, where
`Bm` has row and column sums at most `C`, then `w ↦ opOfEntries b (a w)` is differentiable at
`w₀` in the operator norm, and the entries of the derivative are the derivatives of the
entries. -/
theorem hasDerivAt_opOfEntries (b : HilbertBasis X ℂ H) (a : ℂ → X → X → ℂ) (Bm : X → X → ℝ)
    {C r : ℝ} (hr : 0 < r) (w₀ : ℂ) (hC : 0 ≤ C)
    (hdiff : ∀ x y, DifferentiableOn ℂ (fun w ↦ a w x y) (ball w₀ r))
    (hle : ∀ w ∈ ball w₀ r, ∀ x y, ‖a w x y‖ ≤ Bm x y)
    (hrow : ∀ x (s : Finset X), ∑ y ∈ s, Bm x y ≤ C)
    (hcol : ∀ y (s : Finset X), ∑ x ∈ s, Bm x y ≤ C) :
    HasDerivAt (fun w ↦ opOfEntries b (a w))
      (opOfEntries b fun x y ↦ deriv (fun w ↦ a w x y) w₀) w₀ := by
  have hw₀ : w₀ ∈ ball w₀ r := mem_ball_self hr
  have hSch : ∀ w ∈ ball w₀ r, SchurBound (a w) C := fun w hw ↦
    ⟨fun x s ↦ (Finset.sum_le_sum fun y _ ↦ hle w hw x y).trans (hrow x s),
      fun y s ↦ (Finset.sum_le_sum fun x _ ↦ hle w hw x y).trans (hcol y s)⟩
  -- the derivative matrix
  have hd : ∀ x y, ‖deriv (fun w ↦ a w x y) w₀‖ ≤ 2 / r * Bm x y := by
    intro x y
    have := norm_deriv_le_of_ball hr (hdiff x y) (fun z hz ↦ hle z hz x y)
      (mem_ball_self (half_pos hr))
    calc _ ≤ 2 * Bm x y / r := this
      _ = 2 / r * Bm x y := by ring
  have hSchd : SchurBound (fun x y ↦ deriv (fun w ↦ a w x y) w₀) (2 / r * C) :=
    ⟨fun x s ↦ (Finset.sum_le_sum fun y _ ↦ hd x y).trans (by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hrow x s) (by positivity)),
      fun y s ↦ (Finset.sum_le_sum fun x _ ↦ hd x y).trans (by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hcol y s) (by positivity))⟩
  have hCd : 0 ≤ 2 / r * C := by positivity
  -- the remainder
  have hrem : ∀ h : ℂ, ‖h‖ < r / 4 →
      ‖opOfEntries b (a (w₀ + h)) - opOfEntries b (a w₀)
          - h • opOfEntries b (fun x y ↦ deriv (fun w ↦ a w x y) w₀)‖
        ≤ 8 * C / r ^ 2 * ‖h‖ ^ 2 := by
    intro h hh
    have hwh : w₀ + h ∈ ball w₀ r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
    have hre : ∀ x y, ‖a (w₀ + h) x y - a w₀ x y - h * deriv (fun w ↦ a w x y) w₀‖
        ≤ 8 / r ^ 2 * ‖h‖ ^ 2 * Bm x y := by
      intro x y
      have := norm_taylor_one_le hr (hdiff x y) (fun z hz ↦ hle z hz x y) hh
      rw [smul_eq_mul] at this
      calc _ ≤ 8 * Bm x y / r ^ 2 * ‖h‖ ^ 2 := this
        _ = 8 / r ^ 2 * ‖h‖ ^ 2 * Bm x y := by ring
    have hSr : SchurBound
        (fun x y ↦ a (w₀ + h) x y - a w₀ x y - h * deriv (fun w ↦ a w x y) w₀)
        (8 / r ^ 2 * ‖h‖ ^ 2 * C) :=
      ⟨fun x s ↦ (Finset.sum_le_sum fun y _ ↦ hre x y).trans (by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hrow x s) (by positivity)),
        fun y s ↦ (Finset.sum_le_sum fun x _ ↦ hre x y).trans (by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hcol y s) (by positivity))⟩
    have heq : opOfEntries b (a (w₀ + h)) - opOfEntries b (a w₀)
          - h • opOfEntries b (fun x y ↦ deriv (fun w ↦ a w x y) w₀)
        = opOfEntries b
          (fun x y ↦ a (w₀ + h) x y - a w₀ x y - h * deriv (fun w ↦ a w x y) w₀) := by
      refine eq_opOfEntries b fun x y ↦ ?_
      rw [sub_apply, sub_apply, smul_apply, inner_sub_right, inner_sub_right, inner_smul_right,
        opOfEntries_entry b hC (hSch _ hwh), opOfEntries_entry b hC (hSch _ hw₀),
        opOfEntries_entry b hCd hSchd]
    rw [heq]
    calc _ ≤ 8 / r ^ 2 * ‖h‖ ^ 2 * C := norm_opOfEntries_le b (by positivity) hSr
      _ = 8 * C / r ^ 2 * ‖h‖ ^ 2 := by ring
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun h : ℂ ↦ opOfEntries b (a (w₀ + h)) - opOfEntries b (a w₀)
      - h • opOfEntries b (fun x y ↦ deriv (fun w ↦ a w x y) w₀))
      =O[𝓝 0] fun h : ℂ ↦ h ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (8 * C / r ^ 2) ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < r / 4 by positivity)] with h hh
    rw [norm_pow]
    exact hrem h (by simpa using hh)
  exact hO.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num))

end entries

section strip

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A family of bounded operators that is holomorphic in the strip `|Im w| < ρ`, bounded by `C`
there, and self-adjoint on the real axis. -/
structure StripFamily (T : ℂ → H →L[ℂ] H) (ρ C : ℝ) : Prop where
  diff : DifferentiableOn ℂ T {w | |w.im| < ρ}
  bound : ∀ w, |w.im| < ρ → ‖T w‖ ≤ C
  sa : ∀ x : ℝ, IsSelfAdjoint (T x)

theorem isOpen_strip (ρ : ℝ) : IsOpen {w : ℂ | |w.im| < ρ} :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

theorem convex_strip (ρ : ℝ) : Convex ℝ {w : ℂ | |w.im| < ρ} := by
  have h : {w : ℂ | |w.im| < ρ} = Complex.imLm ⁻¹' (Ioo (-ρ) ρ) := by
    ext w; simp [abs_lt]
  rw [h]
  exact (convex_Ioo _ _).linear_preimage Complex.imLm

theorem norm_sub_re (w : ℂ) : ‖w - (w.re : ℂ)‖ = |w.im| := by
  have h : w - (w.re : ℂ) = (w.im : ℂ) * I := by apply Complex.ext <;> simp
  rw [h, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- `‖T w - T (Re w)‖ ≤ (2C/ρ) |Im w|` for `|Im w| < ρ/2`: the bound
`‖Δ_{iζ} Ĥ_q‖ ≤ C_j ‖ζ‖` of the proof of Lemma S2.7. -/
theorem StripFamily.norm_sub_re_le {T : ℂ → H →L[ℂ] H} {ρ C : ℝ} (hT : StripFamily T ρ C)
    (hρ : 0 < ρ) {w : ℂ} (hw : |w.im| < ρ / 2) : ‖T w - T w.re‖ ≤ 2 * C / ρ * |w.im| := by
  have hsub : {z : ℂ | |z.im| < ρ / 2} ⊆ {z | |z.im| < ρ} := fun z hz ↦ by
    simp only [mem_setOf_eq] at hz ⊢; linarith
  have hda : ∀ z ∈ {z : ℂ | |z.im| < ρ / 2}, DifferentiableAt ℂ T z := fun z hz ↦
    (hT.diff z (hsub hz)).differentiableAt ((isOpen_strip ρ).mem_nhds (hsub hz))
  have hder : ∀ z ∈ {z : ℂ | |z.im| < ρ / 2}, ‖deriv T z‖ ≤ 2 * C / ρ := by
    intro z hz
    have hcl : closedBall z (ρ / 2) ⊆ {z | |z.im| < ρ} := by
      intro y hy
      simp only [mem_setOf_eq] at hz ⊢
      have h1 : |y.im - z.im| ≤ ‖y - z‖ := by
        rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
      have h2 : ‖y - z‖ ≤ ρ / 2 := by rw [← dist_eq_norm]; exact mem_closedBall.mp hy
      have h3 : |y.im| ≤ |y.im - z.im| + |z.im| := by
        have := abs_add_le (y.im - z.im) z.im
        simpa using this
      linarith
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hρ)
      (hT.diff.diffContOnCl_ball hcl) fun y hy ↦ hT.bound y (hcl (sphere_subset_closedBall hy))
    calc ‖deriv T z‖ ≤ C / (ρ / 2) := this
      _ = 2 * C / ρ := by field_simp
  have hre : ((w.re : ℂ)) ∈ {z : ℂ | |z.im| < ρ / 2} := by
    simp only [mem_setOf_eq, ofReal_im, abs_zero]; positivity
  have key := Convex.norm_image_sub_le_of_norm_deriv_le hda hder (convex_strip (ρ / 2)) hre
    (show w ∈ {z : ℂ | |z.im| < ρ / 2} from hw)
  rwa [norm_sub_re] at key

end strip

section expBound

variable {A : Type*} [CStarAlgebra A]

/-- `‖e^{i(a + d)}‖ ≤ e^{‖d‖}` for self-adjoint `a` and arbitrary `d`. -/
theorem norm_exp_I_smul_add_le {a : A} (ha : IsSelfAdjoint a) (d : A) :
    ‖exp (I • (a + d))‖ ≤ Real.exp ‖d‖ := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim (exp (I • (a + d))) 0, norm_zero]; exact (Real.exp_pos _).le
  set u : ℝ → A := fun s ↦ exp (s • (-(I • a))) * exp (s • (I • (a + d))) with hu
  set u' : ℝ → A := fun s ↦ exp (s • (-(I • a))) * (I • d) * exp (s • (I • (a + d))) with hu'
  have hderiv : ∀ s : ℝ, HasDerivAt u (u' s) s := by
    intro s
    have h1 : HasDerivAt (fun v : ℝ ↦ exp (v • (-(I • a))))
        (exp (s • (-(I • a))) * (-(I • a))) s := hasDerivAt_exp_smul_const (-(I • a)) s
    have h2 : HasDerivAt (fun v : ℝ ↦ exp (v • (I • (a + d))))
        ((I • (a + d)) * exp (s • (I • (a + d)))) s := hasDerivAt_exp_smul_const' (I • (a + d)) s
    have := h1.mul h2
    convert this using 1
    simp only [hu', smul_add, mul_add, add_mul, neg_mul, mul_neg, mul_assoc]
    abel
  have e1 : ∀ s : ℝ, s • (-(I • a)) = I • ((-s) • a) := by
    intro s
    rw [smul_neg, neg_smul, smul_neg, smul_comm]
  have hsa : ∀ s : ℝ, IsSelfAdjoint ((-s) • a) := fun s ↦ (IsSelfAdjoint.all (-s)).smul ha
  have hnu : ∀ s, ‖u s‖ = ‖exp (s • (I • (a + d)))‖ := by
    intro s
    simp only [hu]
    rw [e1, norm_exp_I_smul_mul (hsa s)]
  have hnu' : ∀ s, ‖u' s‖ ≤ ‖d‖ * ‖u s‖ := by
    intro s
    rw [hnu]
    simp only [hu']
    rw [e1, mul_assoc, norm_exp_I_smul_mul (hsa s)]
    calc ‖I • d * exp (s • (I • (a + d)))‖ ≤ ‖I • d‖ * ‖exp (s • (I • (a + d)))‖ :=
          norm_mul_le _ _
      _ = ‖d‖ * ‖exp (s • (I • (a + d)))‖ := by rw [norm_smul, norm_I, one_mul]
  have h0 : ‖u 0‖ ≤ 1 := by
    simp only [hu, zero_smul, NormedSpace.exp_zero, mul_one]
    exact (CStarRing.norm_one (E := A)).le
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le (f := u) (f' := u') (δ := 1)
    (K := ‖d‖) (ε := 0) (a := 0) (b := 1)
    (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hderiv s).hasDerivWithinAt) h0 (fun s _ ↦ by simpa using hnu' s) 1
    (right_mem_Icc.mpr zero_le_one)
  rw [gronwallBound_ε0, hnu] at hG
  simpa using hG

/-- `‖e^{it(a + d)}‖ ≤ e^{|t| ‖d‖}` for self-adjoint `a`, arbitrary `d` and real `t`. -/
theorem norm_exp_I_smul_smul_add_le {a : A} (ha : IsSelfAdjoint a) (d : A) (t : ℝ) :
    ‖exp (I • (t • (a + d)))‖ ≤ Real.exp (|t| * ‖d‖) := by
  have := norm_exp_I_smul_add_le ((IsSelfAdjoint.all t).smul ha) (t • d)
  rwa [← smul_add, norm_smul, Real.norm_eq_abs] at this

theorem continuous_exp_I_smul_smul (a : A) : Continuous fun t : ℝ ↦ exp (I • (t • a)) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  exact NormedSpace.exp_continuous.comp (continuous_const.smul (continuous_id.smul continuous_const))

theorem integrable_gaussWeight_smul_exp {a : A} (ha : IsSelfAdjoint a) {ε : ℝ} (hε : 0 < ε)
    (E : ℝ) : Integrable fun t : ℝ ↦ gaussWeight ε E t • exp (I • (t • a)) := by
  refine Integrable.mono' (integrable_gaussWeight hε E).norm
    ((continuous_gaussWeight ε E).smul (continuous_exp_I_smul_smul a)).aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (norm_exp_I_smul_le_one ((IsSelfAdjoint.all t).smul ha))

/-- The Fourier representation of `δ_ε(E - a)` for self-adjoint `a`:
`δ_ε(E - a) = ∫ w(t) e^{ita} dt`. -/
theorem cfc_gauss_eq_integral {a : A} (ha : IsSelfAdjoint a) {ε : ℝ} (hε : 0 < ε) (E : ℝ) :
    cfc (fun x : ℝ ↦ gauss ε (E - x)) a = ∫ t : ℝ, gaussWeight ε E t • exp (I • (t • a)) := by
  have h1 : cfc (fun x : ℝ ↦ gauss ε (E - x)) a
      = cfc (fun z : ℂ ↦ ∫ t : ℝ, gaussWeight ε E t * cexp (I * t * z)) a := by
    rw [cfc_real_eq_complex (fun x : ℝ ↦ gauss ε (E - x)) ha]
    refine cfc_congr fun z hz ↦ ?_
    have hz' : z = (z.re : ℂ) := ha.mem_spectrum_eq_re hz
    rw [hz', gauss_fourier hε E z.re, ofReal_re]
  rw [h1]
  have hf : ContinuousOn
      (Function.uncurry fun (t : ℝ) (z : ℂ) ↦ gaussWeight ε E t * cexp (I * t * z))
      (univ ×ˢ spectrum ℂ a) := by
    have hw := continuous_gaussWeight ε E
    have : Continuous fun p : ℝ × ℂ ↦ gaussWeight ε E p.1 * cexp (I * p.1 * p.2) := by fun_prop
    exact this.continuousOn
  have hbound : ∀ᵐ t : ℝ, ∀ z ∈ spectrum ℂ a,
      ‖gaussWeight ε E t * cexp (I * t * z)‖ ≤ ‖gaussWeight ε E t‖ := by
    refine ae_of_all _ fun t z hz ↦ ?_
    have hz' : z = (z.re : ℂ) := ha.mem_spectrum_eq_re hz
    have he : I * (t : ℂ) * z = ((t * z.re : ℝ) : ℂ) * I := by
      rw [hz']; push_cast; simp only [ofReal_re]; ring
    rw [Complex.norm_mul, he, norm_exp_ofReal_mul_I, mul_one]
  rw [cfc_integral (fun (t : ℝ) (z : ℂ) ↦ gaussWeight ε E t * cexp (I * t * z))
    (fun t ↦ ‖gaussWeight ε E t‖) a hf hbound (integrable_gaussWeight hε E).norm.hasFiniteIntegral
    ha.isStarNormal]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only []
  rw [cfc_const_mul (gaussWeight ε E t) (fun z : ℂ ↦ cexp (I * t * z)) a, cfc_cexp_I_mul ha]

end expBound

section majorant

/-- The integrable bound `(1/2π) e^{-ε²t²/2} e^{η|t|}` of the Fourier integrand. -/
noncomputable def gaussMaj (ε η : ℝ) (t : ℝ) : ℝ :=
  1 / (2 * Real.pi) * Real.exp (-(ε ^ 2 / 2) * t ^ 2) * Real.exp (|t| * η)

private noncomputable def gaussShift (ε η s : ℝ) (t : ℝ) : ℝ :=
  1 / (2 * Real.pi) * Real.exp (η ^ 2 / (2 * ε ^ 2)) * Real.exp (-(ε ^ 2 / 2) * (t - s) ^ 2)

private theorem integrable_gaussShift {ε : ℝ} (hε : 0 < ε) (η s : ℝ) :
    Integrable (gaussShift ε η s) := by
  have hb : 0 < ε ^ 2 / 2 := by positivity
  exact ((integrable_exp_neg_mul_sq hb).comp_sub_right s).const_mul _

private theorem integral_gaussShift {ε : ℝ} (hε : 0 < ε) (η s : ℝ) :
    ∫ t, gaussShift ε η s t = Real.exp (η ^ 2 / (2 * ε ^ 2)) / (ε * √(2 * Real.pi)) := by
  unfold gaussShift
  rw [integral_const_mul, integral_sub_right_eq_self (fun t : ℝ ↦ Real.exp (-(ε ^ 2 / 2) * t ^ 2)) s,
    integral_gaussian]
  have h2 : Real.pi / (ε ^ 2 / 2) = (√(2 * Real.pi) / ε) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp
  rw [h2, Real.sqrt_sq (by positivity)]
  have hs : √(2 * Real.pi) * √(2 * Real.pi) = 2 * Real.pi := Real.mul_self_sqrt (by positivity)
  have hs0 : 0 < √(2 * Real.pi) := by positivity
  field_simp
  nlinarith [hs]

private theorem gaussMaj_le {ε : ℝ} (hε : 0 < ε) (η t : ℝ) :
    gaussMaj ε η t ≤ gaussShift ε η (η / ε ^ 2) t + gaussShift ε η (-(η / ε ^ 2)) t := by
  have hexp : Real.exp (|t| * η) ≤ Real.exp (t * η) + Real.exp (-t * η) := by
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [Real.exp_pos (-t * η)]
    · rw [h]; linarith [Real.exp_pos (t * η)]
  have e1 : Real.exp (η ^ 2 / (2 * ε ^ 2)) * Real.exp (-(ε ^ 2 / 2) * (t - η / ε ^ 2) ^ 2)
      = Real.exp (-(ε ^ 2 / 2) * t ^ 2) * Real.exp (t * η) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have e2 : Real.exp (η ^ 2 / (2 * ε ^ 2)) * Real.exp (-(ε ^ 2 / 2) * (t - -(η / ε ^ 2)) ^ 2)
      = Real.exp (-(ε ^ 2 / 2) * t ^ 2) * Real.exp (-t * η) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  unfold gaussMaj gaussShift
  have hpi : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  calc 1 / (2 * Real.pi) * Real.exp (-(ε ^ 2 / 2) * t ^ 2) * Real.exp (|t| * η)
      ≤ 1 / (2 * Real.pi) * Real.exp (-(ε ^ 2 / 2) * t ^ 2)
          * (Real.exp (t * η) + Real.exp (-t * η)) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg hpi (Real.exp_pos _).le)
    _ = _ := by
        rw [mul_assoc (1 / (2 * Real.pi)) (Real.exp (η ^ 2 / (2 * ε ^ 2))), e1,
          mul_assoc (1 / (2 * Real.pi)) (Real.exp (η ^ 2 / (2 * ε ^ 2))), e2]
        ring

theorem gaussMaj_nonneg (ε η t : ℝ) : 0 ≤ gaussMaj ε η t := by
  unfold gaussMaj; positivity

theorem continuous_gaussMaj (ε η : ℝ) : Continuous (gaussMaj ε η) := by
  unfold gaussMaj; fun_prop

theorem integrable_gaussMaj {ε : ℝ} (hε : 0 < ε) (η : ℝ) : Integrable (gaussMaj ε η) := by
  refine Integrable.mono' ((integrable_gaussShift hε η (η / ε ^ 2)).add
      (integrable_gaussShift hε η (-(η / ε ^ 2))))
    (continuous_gaussMaj ε η).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (gaussMaj_nonneg ε η t)]
  exact gaussMaj_le hε η t

theorem integral_gaussMaj_le {ε : ℝ} (hε : 0 < ε) (η : ℝ) :
    ∫ t, gaussMaj ε η t ≤ 2 * Real.exp (η ^ 2 / (2 * ε ^ 2)) / (ε * √(2 * Real.pi)) := by
  calc ∫ t, gaussMaj ε η t
      ≤ ∫ t, (gaussShift ε η (η / ε ^ 2) t + gaussShift ε η (-(η / ε ^ 2)) t) :=
        integral_mono (integrable_gaussMaj hε η)
          ((integrable_gaussShift hε η _).add (integrable_gaussShift hε η _))
          fun t ↦ gaussMaj_le hε η t
    _ = _ := by
        rw [integral_add (integrable_gaussShift hε η _) (integrable_gaussShift hε η _),
          integral_gaussShift hε, integral_gaussShift hε]
        ring

theorem gaussMaj_mono {ε η η' : ℝ} (h : η ≤ η') (t : ℝ) : gaussMaj ε η t ≤ gaussMaj ε η' t := by
  unfold gaussMaj
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left h (abs_nonneg t)

end majorant

/-- **An integral of holomorphic functions with an integrable bound is holomorphic.** -/
theorem differentiableOn_integral_of_dominated {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℂ → α → ℂ} {U : Set ℂ} (hU : IsOpen U) {bound : α → ℝ}
    (hF_meas : ∀ w ∈ U, AEStronglyMeasurable (F w) μ)
    (h_bound : ∀ w ∈ U, ∀ a, ‖F w a‖ ≤ bound a) (bound_integrable : Integrable bound μ)
    (h_diff : ∀ a, DifferentiableOn ℂ (fun w ↦ F w a) U) :
    DifferentiableOn ℂ (fun w ↦ ∫ a, F w a ∂μ) U := by
  intro w₀ hw₀
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU w₀ hw₀
  obtain ⟨r, hr⟩ : ∃ r, r = δ / 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hsub : ball w₀ r ⊆ U := (ball_subset_ball (by rw [hr]; linarith)).trans hball
  have hda : ∀ a, ∀ x ∈ ball w₀ r,
      HasDerivAt (fun w ↦ F w a) (deriv (fun w ↦ F w a) x) x := fun a x hx ↦
    ((h_diff a x (hsub hx)).differentiableAt (hU.mem_nhds (hsub hx))).hasDerivAt
  have hdb : ∀ a, ∀ x ∈ ball w₀ r, ‖deriv (fun w ↦ F w a) x‖ ≤ bound a / r := by
    intro a x hx
    have hcl : closedBall x r ⊆ U := by
      refine Subset.trans (fun y hy ↦ ?_) hball
      rw [mem_closedBall] at hy
      rw [mem_ball] at hx ⊢
      calc dist y w₀ ≤ dist y x + dist x w₀ := dist_triangle _ _ _
        _ < r + r := add_lt_add_of_le_of_lt hy hx
        _ = δ := by rw [hr]; ring
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0
      ((h_diff a).diffContOnCl_ball hcl) fun y hy ↦
        h_bound y (hcl (sphere_subset_closedBall hy)) a
  -- measurability of the derivative at `w₀`: a limit of difference quotients
  have hmeas : AEStronglyMeasurable (fun a ↦ deriv (fun w ↦ F w a) w₀) μ := by
    set tn : ℕ → ℂ := fun n ↦ ((r / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) with htn
    have hpos : ∀ n : ℕ, 0 < r / ((n + 2 : ℕ) : ℝ) := fun n ↦ by positivity
    have htn0 : ∀ n, tn n ≠ 0 := fun n ↦ by
      simp only [htn, ne_eq, ofReal_eq_zero]; exact (hpos n).ne'
    have hlim0 : Tendsto tn atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ r / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat r).comp (tendsto_add_atTop_nat 2)
      have h2 : Tendsto tn atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp h1
      rwa [ofReal_zero] at h2
    have htnlim : Tendsto tn atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim0, Eventually.of_forall htn0⟩
    have htnball : ∀ n, w₀ + tn n ∈ ball w₀ r := by
      intro n
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      simp only [htn, Complex.norm_real, Real.norm_of_nonneg (hpos n).le]
      refine div_lt_self hr0 ?_
      push_cast
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n a ↦ (tn n)⁻¹ • (F (w₀ + tn n) a - F w₀ a)) (fun n ↦ ?_)
      (ae_of_all _ fun a ↦ ?_)
    · have := ((hF_meas _ (hsub (htnball n))).sub (hF_meas _ hw₀)).const_smul (tn n)⁻¹
      exact this
    · exact (hda a w₀ (mem_ball_self hr0)).tendsto_slope_zero.comp htnlim
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (x₀ := w₀)
    (s := ball w₀ r) (bound := fun a ↦ bound a / r)
    (F' := fun x a ↦ deriv (fun w ↦ F w a) x) (ball_mem_nhds w₀ hr0)
    (eventually_of_mem (ball_mem_nhds w₀ hr0) fun x hx ↦ hF_meas x (hsub hx))
    (bound_integrable.mono' (hF_meas w₀ hw₀) (ae_of_all _ fun a ↦ h_bound w₀ hw₀ a))
    hmeas (ae_of_all _ fun a x hx ↦ hdb a x hx) (bound_integrable.div_const r)
    (ae_of_all _ fun a x hx ↦ hda a x hx)
  exact key.2.differentiableAt.differentiableWithinAt

section gaussEntry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `∫ w(t) ⟨u, e^{itT} v⟩ dt`, where `w` is the weight of the Fourier representation of
`x ↦ δ_ε(E - x)`. For self-adjoint `T` this is `⟨u, δ_ε(E - T) v⟩` (`gaussEntry_eq_cfc`); the
integral is also defined when `T` is not self-adjoint. -/
noncomputable def gaussEntry (ε E : ℝ) (T : H →L[ℂ] H) (u v : H) : ℂ :=
  ∫ t : ℝ, gaussWeight ε E t * inner ℂ u (exp (I • (t • T)) v)

/-- The functional `X ↦ ⟨u, X v⟩` on the bounded operators. -/
noncomputable def entryCLM (u v : H) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ H v)

omit [CompleteSpace H] in
theorem entryCLM_apply (u v : H) (X : H →L[ℂ] H) : entryCLM u v X = inner ℂ u (X v) := rfl

/-- For self-adjoint `T`, `gaussEntry ε E T u v = ⟨u, δ_ε(E - T) v⟩`. -/
theorem gaussEntry_eq_cfc {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {ε : ℝ} (hε : 0 < ε) (E : ℝ)
    (u v : H) :
    gaussEntry ε E T u v = inner ℂ u (cfc (fun x : ℝ ↦ gauss ε (E - x)) T v) := by
  rw [cfc_gauss_eq_integral hT hε E, ← entryCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm _ (integrable_gaussWeight_smul_exp hT hε E)]
  unfold gaussEntry
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [entryCLM_apply, smul_apply, inner_smul_right]

theorem norm_inner_exp_le {T₀ : H →L[ℂ] H} (h₀ : IsSelfAdjoint T₀) (D : H →L[ℂ] H) (t : ℝ)
    (u v : H) :
    ‖inner ℂ u (exp (I • (t • (T₀ + D))) v)‖ ≤ ‖u‖ * ‖v‖ * Real.exp (|t| * ‖D‖) := by
  calc ‖inner ℂ u (exp (I • (t • (T₀ + D))) v)‖
      ≤ ‖u‖ * ‖exp (I • (t • (T₀ + D))) v‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖exp (I • (t • (T₀ + D)))‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ ‖u‖ * (Real.exp (|t| * ‖D‖) * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (norm_exp_I_smul_smul_add_le h₀ D t) (norm_nonneg _)) (norm_nonneg _)
    _ = ‖u‖ * ‖v‖ * Real.exp (|t| * ‖D‖) := by ring

theorem continuous_gaussEntry_integrand (ε E : ℝ) (T : H →L[ℂ] H) (u v : H) :
    Continuous fun t : ℝ ↦ gaussWeight ε E t * inner ℂ u (exp (I • (t • T)) v) :=
  (continuous_gaussWeight ε E).mul
    ((entryCLM u v).continuous.comp (continuous_exp_I_smul_smul T))

theorem norm_gaussEntry_integrand_le {T₀ : H →L[ℂ] H} (h₀ : IsSelfAdjoint T₀)
    {D : H →L[ℂ] H} {η : ℝ} (hD : ‖D‖ ≤ η) (ε E : ℝ) (u v : H) (t : ℝ) :
    ‖gaussWeight ε E t * inner ℂ u (exp (I • (t • (T₀ + D))) v)‖
      ≤ ‖u‖ * ‖v‖ * gaussMaj ε η t := by
  rw [norm_mul, norm_gaussWeight]
  have h1 := norm_inner_exp_le h₀ D t u v
  have h2 : Real.exp (|t| * ‖D‖) ≤ Real.exp (|t| * η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hD (abs_nonneg t))
  have h3 : (0 : ℝ) ≤ 1 / (2 * Real.pi) * Real.exp (-(ε ^ 2 / 2) * t ^ 2) := by positivity
  calc 1 / (2 * Real.pi) * Real.exp (-(ε ^ 2 / 2) * t ^ 2)
        * ‖inner ℂ u (exp (I • (t • (T₀ + D))) v)‖
      ≤ 1 / (2 * Real.pi) * Real.exp (-(ε ^ 2 / 2) * t ^ 2)
        * (‖u‖ * ‖v‖ * Real.exp (|t| * η)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))) h3
    _ = ‖u‖ * ‖v‖ * gaussMaj ε η t := by unfold gaussMaj; ring

/-- **Bound of the Gaussian of a perturbed self-adjoint operator.** For `T₀` self-adjoint and
`‖D‖ ≤ η`: `|⟨u, δ_ε(E - T₀ - D) v⟩| ≤ 2 e^{η²/(2ε²)} / (ε √(2π)) ‖u‖ ‖v‖`. -/
theorem norm_gaussEntry_le {T₀ : H →L[ℂ] H} (h₀ : IsSelfAdjoint T₀) {D : H →L[ℂ] H} {ε η : ℝ}
    (hε : 0 < ε) (hD : ‖D‖ ≤ η) (E : ℝ) (u v : H) :
    ‖gaussEntry ε E (T₀ + D) u v‖
      ≤ ‖u‖ * ‖v‖ * (2 * Real.exp (η ^ 2 / (2 * ε ^ 2)) / (ε * √(2 * Real.pi))) := by
  unfold gaussEntry
  calc ‖∫ t : ℝ, gaussWeight ε E t * inner ℂ u (exp (I • (t • (T₀ + D))) v)‖
      ≤ ∫ t : ℝ, ‖u‖ * ‖v‖ * gaussMaj ε η t :=
        norm_integral_le_of_norm_le ((integrable_gaussMaj hε η).const_mul _)
          (ae_of_all _ fun t ↦ norm_gaussEntry_integrand_le h₀ hD ε E u v t)
    _ = ‖u‖ * ‖v‖ * ∫ t : ℝ, gaussMaj ε η t := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_gaussMaj_le hε η)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- **Analyticity of the Gaussian along a holomorphic family.** If `T` is holomorphic on the
open set `U` and every `T w`, `w ∈ U`, is a self-adjoint operator plus an operator of norm at
most `η`, then `w ↦ gaussEntry ε E (T w) u v` is holomorphic on `U`. -/
theorem differentiableOn_gaussEntry {T : ℂ → H →L[ℂ] H} {U : Set ℂ} (hU : IsOpen U)
    (hT : DifferentiableOn ℂ T U) {ε η : ℝ} (hε : 0 < ε)
    (hsplit : ∀ w ∈ U, ∃ T₀ D : H →L[ℂ] H, IsSelfAdjoint T₀ ∧ ‖D‖ ≤ η ∧ T w = T₀ + D) (E : ℝ)
    (u v : H) : DifferentiableOn ℂ (fun w ↦ gaussEntry ε E (T w) u v) U := by
  unfold gaussEntry
  refine differentiableOn_integral_of_dominated hU (bound := fun t ↦ ‖u‖ * ‖v‖ * gaussMaj ε η t)
    (fun w _ ↦ (continuous_gaussEntry_integrand ε E (T w) u v).aestronglyMeasurable)
    (fun w hw t ↦ ?_) ((integrable_gaussMaj hε η).const_mul _) (fun t ↦ ?_)
  · obtain ⟨T₀, D, h₀, hD, hw⟩ := hsplit w hw
    rw [hw]
    exact norm_gaussEntry_integrand_le h₀ hD ε E u v t
  · have hexp : Differentiable ℂ fun X : H →L[ℂ] H ↦ exp (I • (t • X)) := by
      intro X
      have h1 : DifferentiableAt ℂ (fun X : H →L[ℂ] H ↦ I • (t • X)) X :=
        (differentiableAt_id.const_smul t).const_smul I
      exact ((NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt).comp X h1
    have hΦ : Differentiable ℂ fun X : H →L[ℂ] H ↦ entryCLM u v (exp (I • (t • X))) :=
      (entryCLM u v).differentiable.comp hexp
    exact (hΦ.comp_differentiableOn hT).const_mul _

/-- Conjugation by a unitary that maps `u` to a multiple of `u` does not change
`gaussEntry ε E T u u`. -/
theorem gaussEntry_conj_unitary {V : H →L[ℂ] H} (hV : V ∈ unitary (H →L[ℂ] H)) {u : H} {c : ℂ}
    (hc : ‖c‖ = 1) (hVu : V u = c • u) (ε E : ℝ) (T : H →L[ℂ] H) :
    gaussEntry ε E (star V * T * V) u u = gaussEntry ε E T u u := by
  unfold gaussEntry
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only []
  congr 1
  obtain ⟨h1, h2⟩ := Unitary.mem_iff.mp hV
  let y : (H →L[ℂ] H)ˣ := ⟨V, star V, h2, h1⟩
  have hconj : exp (I • (t • (star V * T * V))) = star V * exp (I • (t • T)) * V := by
    let : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
    have := NormedSpace.exp_units_conj' y (I • (t • T))
    have e : (↑y⁻¹ : H →L[ℂ] H) * (I • (t • T)) * (↑y : H →L[ℂ] H)
        = I • (t • (star V * T * V)) := by
      show star V * (I • (t • T)) * V = I • (t • (star V * T * V))
      simp only [mul_smul_comm, smul_mul_assoc]
    rw [e] at this
    exact this
  have hcc : conj c * c = 1 := by rw [Complex.conj_mul', hc]; simp
  rw [hconj, mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, hVu, map_smul, inner_smul_left, inner_smul_right,
    ← mul_assoc, hcc, one_mul]

/-- **Lemma S2.7 and Corollaries S2.1, S2.2, operator form.** Let `T` be holomorphic and bounded
by `C` in the strip `|Im w| < ρ` and self-adjoint on the real axis, let `T (w + 1)` be unitarily
equivalent to `T w` by a unitary that maps the unit vector `u` to a multiple of `u`, and let
`0 < ρ_g < ρ/2` with `(2C/ρ) ρ_g ≤ ε`. Then `w ↦ gaussEntry ε E (T w) u u`, which is
`⟨u, δ_ε(E - T x) u⟩` for real `x`, is `1`-periodic, continuous in the closed strip
`|Im w| ≤ ρ_g`, holomorphic in its interior and bounded there by `2 e^{1/2} / (ε √(2π))`. -/
theorem StripFamily.stripPeriodic_gaussEntry {T : ℂ → H →L[ℂ] H} {ρ C : ℝ}
    (hT : StripFamily T ρ C) (hρ : 0 < ρ) {ε : ℝ} (hε : 0 < ε) (E : ℝ) {ρg : ℝ}
    (hρg : ρg < ρ / 2) (hρε : 2 * C / ρ * ρg ≤ ε) {u : H} (hu : ‖u‖ = 1)
    (hper : ∀ w : ℂ, |w.im| < ρ → ∃ V : H →L[ℂ] H, V ∈ unitary (H →L[ℂ] H)
      ∧ (∃ c : ℂ, ‖c‖ = 1 ∧ V u = c • u) ∧ star V * T w * V = T (w + 1)) :
    StripPeriodic (fun w ↦ gaussEntry ε E (T w) u u) ρg
      (2 * Real.exp (1 / 2) / (ε * √(2 * Real.pi))) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hT.bound 0 (by simpa using hρ))
  have hsplit : ∀ w : ℂ, |w.im| < ρ / 2 → ∃ T₀ D : H →L[ℂ] H,
      IsSelfAdjoint T₀ ∧ ‖D‖ ≤ 2 * C / ρ * |w.im| ∧ T w = T₀ + D := fun w hw ↦
    ⟨T w.re, T w - T w.re, hT.sa w.re, hT.norm_sub_re_le hρ hw, by abel⟩
  have hdiff : DifferentiableOn ℂ (fun w ↦ gaussEntry ε E (T w) u u) {w | |w.im| < ρ / 2} := by
    refine differentiableOn_gaussEntry (η := 2 * C / ρ * (ρ / 2)) (isOpen_strip _)
      (hT.diff.mono fun w hw ↦ ?_) hε (fun w hw ↦ ?_) E u u
    · simp only [mem_setOf_eq] at hw ⊢; linarith
    · obtain ⟨T₀, D, h₀, hD, hw'⟩ := hsplit w hw
      refine ⟨T₀, D, h₀, hD.trans ?_, hw'⟩
      exact mul_le_mul_of_nonneg_left (le_of_lt hw) (by positivity)
  have hsub : {w : ℂ | |w.im| ≤ ρg} ⊆ {w | |w.im| < ρ / 2} := fun w hw ↦ by
    simp only [mem_setOf_eq] at hw ⊢; linarith
  refine ⟨hdiff.continuousOn.mono hsub, hdiff.mono fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · simp only [mem_setOf_eq] at hw ⊢; linarith
  · obtain ⟨V, hV, ⟨c, hc, hVu⟩, hconj⟩ := hper w (by linarith)
    rw [← hconj]
    exact gaussEntry_conj_unitary hV hc hVu ε E (T w)
  · obtain ⟨T₀, D, h₀, hD, hw'⟩ := hsplit w (by linarith)
    have hDε : ‖D‖ ≤ ε := hD.trans ((mul_le_mul_of_nonneg_left hw (by positivity)).trans hρε)
    have := norm_gaussEntry_le h₀ hε hDε E u u
    rw [hw']
    rw [hu, one_mul, one_mul] at this
    have he : ε ^ 2 / (2 * ε ^ 2) = 1 / 2 := by field_simp
    rwa [he] at this

end gaussEntry

end DosProofs
