import DosProofs.Refit
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Central

/-!
# Lemma S4.1: the Hankel transform of the refitted radial functions

`besselJ m` is the Bessel function of the first kind of integer order `m`, defined by its power
series, and `laguerre m n` (from `Refit`) is the generalized Laguerre polynomial `L_n^{(m)}`.
-/

open Real MeasureTheory Set Filter Topology

namespace DosProofs

/-! ### Gaussian moments -/

theorem moment_integrableOn (j : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun r : ℝ ↦ r ^ (2 * j + 1) * exp (-c * r ^ 2)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq hc (s := ((2 * j + 1 : ℕ) : ℝ))
    (by have : (0 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
  simpa only [Real.rpow_natCast] using h

theorem moment_integral (j : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ r in Ioi (0 : ℝ), r ^ (2 * j + 1) * exp (-c * r ^ 2) = (j.factorial : ℝ) / (2 * c ^ (j + 1)) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((2 * j + 1 : ℕ) : ℝ)) (b := c)
    two_pos (by have : (0 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith) hc
  have e1 : ∀ r : ℝ, r ^ (((2 * j + 1 : ℕ) : ℝ)) * exp (-c * r ^ (2 : ℝ)) =
      r ^ (2 * j + 1) * exp (-c * r ^ 2) := by
    intro r; rw [Real.rpow_natCast, Real.rpow_two]
  simp only [e1] at h
  rw [h]
  have e2 : (((2 * j + 1 : ℕ) : ℝ) + 1) / 2 = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
  have e3 : -(((2 * j + 1 : ℕ) : ℝ) + 1) / 2 = -((j + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [e2, e3, Real.rpow_neg hc.le, Real.rpow_natCast, Nat.cast_add_one,
    Real.Gamma_nat_eq_factorial]
  field_simp

/-! ### The Bessel function of the first kind -/

/-- The `p`-th term of the power series of `J_m(x)`. -/
noncomputable def besselTerm (m : ℕ) (x : ℝ) (p : ℕ) : ℝ :=
  (-1) ^ p * (x / 2) ^ (2 * p + m) / ((p.factorial : ℝ) * ((p + m).factorial : ℝ))

/-- The Bessel function of the first kind of integer order `m`,
`J_m(x) = ∑_p (-1)^p (x/2)^(2p+m) / (p! (p+m)!)`. -/
noncomputable def besselJ (m : ℕ) (x : ℝ) : ℝ := ∑' p, besselTerm m x p

theorem factorial_two_mul_le (p : ℕ) :
    ((2 * p).factorial : ℝ) ≤ 4 ^ p * ((p.factorial : ℝ) * (p.factorial : ℝ)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left p two_pos)
  have h2 : 2 * p - p = p := by omega
  rw [h2] at h1
  have h3 := Nat.centralBinom_le_four_pow p
  rw [Nat.centralBinom_eq_two_mul_choose] at h3
  have : (2 * p).factorial ≤ 4 ^ p * (p.factorial * p.factorial) := by
    rw [← h1, mul_assoc]; exact Nat.mul_le_mul_right _ h3
  exact_mod_cast this

theorem abs_besselTerm_le (m : ℕ) (x : ℝ) (p : ℕ) :
    |besselTerm m x p| ≤
      (|x| / 2) ^ m / (m.factorial : ℝ) * (|x| ^ (2 * p) / ((2 * p).factorial : ℝ)) := by
  have hp : (0 : ℝ) < p.factorial := by exact_mod_cast p.factorial_pos
  have hm : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hpm' : (0 : ℝ) < (p + m).factorial := by exact_mod_cast (p + m).factorial_pos
  have hpm : (p.factorial : ℝ) * m.factorial ≤ (p + m).factorial := by
    exact_mod_cast Nat.le_of_dvd (p + m).factorial_pos (Nat.factorial_mul_factorial_dvd_factorial_add p m)
  have h2p : (0 : ℝ) < (2 * p).factorial := by exact_mod_cast (2 * p).factorial_pos
  have hf := factorial_two_mul_le p
  have hx : 0 ≤ |x| := abs_nonneg x
  have e1 : |besselTerm m x p| = (|x| / 2) ^ m * |x| ^ (2 * p) /
      (4 ^ p * ((p.factorial : ℝ) * (p + m).factorial)) := by
    unfold besselTerm
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_div,
      abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos (mul_pos hp hpm')]
    rw [pow_add, div_pow (|x|) 2 (2 * p), pow_mul (2 : ℝ)]
    field_simp
    norm_num
    ring
  have e2 : (|x| / 2) ^ m / (m.factorial : ℝ) * (|x| ^ (2 * p) / ((2 * p).factorial : ℝ)) =
      (|x| / 2) ^ m * |x| ^ (2 * p) / ((m.factorial : ℝ) * (2 * p).factorial) := by
    field_simp
  rw [e1, e2]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  calc (m.factorial : ℝ) * (2 * p).factorial ≤ m.factorial * (4 ^ p * ((p.factorial : ℝ) *
        p.factorial)) := mul_le_mul_of_nonneg_left hf hm.le
    _ = 4 ^ p * (p.factorial * (p.factorial * m.factorial)) := by ring
    _ ≤ 4 ^ p * (p.factorial * (p + m).factorial) := by gcongr

theorem besselTerm_bound_le (m : ℕ) {x R : ℝ} (h : |x| ≤ R) (p : ℕ) :
    (|x| / 2) ^ m / (m.factorial : ℝ) * (|x| ^ (2 * p) / ((2 * p).factorial : ℝ)) ≤
      (R / 2) ^ m / (m.factorial : ℝ) * (R ^ (2 * p) / ((2 * p).factorial : ℝ)) := by
  have hx : 0 ≤ |x| := abs_nonneg x
  have hR : 0 ≤ R := hx.trans h
  gcongr

theorem summable_besselTerm (m : ℕ) (x : ℝ) : Summable (besselTerm m x) := by
  refine Summable.of_norm_bounded ((Real.hasSum_cosh |x|).summable.mul_left
    ((|x| / 2) ^ m / (m.factorial : ℝ))) fun p ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_besselTerm_le m x p

theorem cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ exp |x| := by
  rw [Real.cosh_eq]
  have h1 : exp x ≤ exp |x| := exp_le_exp.mpr (le_abs_self x)
  have h2 : exp (-x) ≤ exp |x| := exp_le_exp.mpr (neg_le_abs x)
  linarith

theorem abs_besselJ_le (m : ℕ) (x : ℝ) :
    |besselJ m x| ≤ (|x| / 2) ^ m / (m.factorial : ℝ) * Real.cosh x := by
  have hs := summable_besselTerm m x
  have hb := (Real.hasSum_cosh |x|).mul_left ((|x| / 2) ^ m / (m.factorial : ℝ))
  unfold besselJ
  rw [← Real.norm_eq_abs, ← Real.cosh_abs x, ← hb.tsum_eq]
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  refine Summable.tsum_le_tsum (fun p ↦ ?_) hs.norm hb.summable
  rw [Real.norm_eq_abs]
  exact abs_besselTerm_le m x p

theorem abs_besselJ_le_exp (m : ℕ) (x : ℝ) :
    |besselJ m x| ≤ (|x| / 2) ^ m / (m.factorial : ℝ) * exp |x| :=
  (abs_besselJ_le m x).trans (mul_le_mul_of_nonneg_left (cosh_le_exp_abs x) (by positivity))

theorem continuous_besselTerm (m p : ℕ) : Continuous fun x ↦ besselTerm m x p := by
  unfold besselTerm; fun_prop

theorem continuous_besselJ (m : ℕ) : Continuous (besselJ m) := by
  rw [continuous_iff_continuousAt]
  intro x0
  set R := |x0| + 1
  have hR : 0 ≤ R := by positivity
  have hc : ContinuousOn (besselJ m) (Ioo (-R) R) := by
    unfold besselJ
    refine continuousOn_tsum (fun p ↦ (continuous_besselTerm m p).continuousOn)
      ((Real.hasSum_cosh R).summable.mul_left ((R / 2) ^ m / (m.factorial : ℝ)))
      fun p x hx ↦ ?_
    rw [Real.norm_eq_abs]
    have : |x| ≤ R := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
    exact (abs_besselTerm_le m x p).trans (besselTerm_bound_le m this p)
  refine hc.continuousAt (Ioo_mem_nhds ?_ ?_)
  · have := neg_abs_le x0; linarith
  · have := le_abs_self x0; linarith

/-! ### The generating function of the Laguerre polynomials -/

theorem hasSum_exp_real (x : ℝ) : HasSum (fun n ↦ x ^ n / (n.factorial : ℝ)) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

theorem hasSum_antidiagonal {f : ℕ × ℕ → ℝ} {a : ℝ} (hf : HasSum f a) :
    HasSum (fun n ↦ ∑ q ∈ Finset.antidiagonal n, f q) a := by
  have h1 := ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
    hf).sigma fun n ↦ hasSum_fintype _
  convert h1 using 1
  funext n
  simp only [Function.comp_apply, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
  exact (Finset.sum_coe_sort (Finset.antidiagonal n) f).symm

theorem exp_series_shift (m : ℕ) (a b : ℝ) (hb : b ≠ 0) :
    HasSum (fun k ↦ a ^ k / (k.factorial : ℝ) * (1 / b ^ (m + k + 1)))
      (1 / b ^ (m + 1) * exp (a / b)) := by
  have h := (hasSum_exp_real (a / b)).mul_left
    (1 / b ^ (m + 1))
  refine h.congr_fun fun k ↦ ?_
  rw [show m + k + 1 = (m + 1) + k by ring, pow_add, div_pow]
  field_simp

/-- The terms of the double series behind the generating function. -/
noncomputable def lagF (m : ℕ) (y w : ℝ) (q : ℕ × ℕ) : ℝ :=
  y ^ q.1 / (q.1.factorial : ℝ) * w ^ q.1 * (((q.2 + (m + q.1)).choose (m + q.1) : ℝ) * w ^ q.2)

theorem laguerre_antidiagonal (m n : ℕ) (y w : ℝ) :
    ∑ q ∈ Finset.antidiagonal n, lagF m (-y) w q = laguerre m n y * w ^ n := by
  simp only [lagF]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, laguerre, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have e1 : (n - k + (m + k)).choose (m + k) = (n + m).choose (n - k) := by
    rw [show n - k + (m + k) = n + m by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
  have e2 : w ^ n = w ^ k * w ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
  rw [e1, e2, neg_pow y k]
  ring

theorem lagF_inner (m : ℕ) (y : ℝ) {w : ℝ} (hw : ‖w‖ < 1) (k : ℕ) :
    HasSum (fun j ↦ lagF m y w (k, j))
      (y ^ k / (k.factorial : ℝ) * w ^ k * (1 / (1 - w) ^ (m + k + 1))) :=
  (hasSum_choose_mul_geometric_of_norm_lt_one (m + k) hw).mul_left _

/-- `∑_n L_n^{(m)}(y) w^n = (1-w)^{-m-1} e^{-yw/(1-w)}` for `|w| < 1`. -/
theorem laguerre_hasSum (m : ℕ) (y : ℝ) {w : ℝ} (hw : |w| < 1) :
    HasSum (fun n ↦ laguerre m n y * w ^ n) (1 / (1 - w) ^ (m + 1) * exp (-(y * w / (1 - w)))) := by
  have hw1 : 0 < 1 - w := by have := le_abs_self w; linarith
  have haw1 : 0 < 1 - |w| := by linarith
  let f : ℕ × ℕ → ℝ := lagF m (-y) w
  let g : ℕ × ℕ → ℝ := lagF m |y| |w|
  have inner : ∀ k, HasSum (fun j ↦ f (k, j))
      ((-y) ^ k / (k.factorial : ℝ) * w ^ k * (1 / (1 - w) ^ (m + k + 1))) := fun k ↦
    lagF_inner m (-y) (by rwa [Real.norm_eq_abs]) k
  have innerg : ∀ k, HasSum (fun j ↦ g (k, j))
      (|y| ^ k / (k.factorial : ℝ) * |w| ^ k * (1 / (1 - |w|) ^ (m + k + 1))) := fun k ↦
    lagF_inner m |y| (by rwa [Real.norm_eq_abs, abs_abs]) k
  have outer : HasSum (fun k ↦ (-y) ^ k / (k.factorial : ℝ) * w ^ k * (1 / (1 - w) ^ (m + k + 1)))
      (1 / (1 - w) ^ (m + 1) * exp (-(y * w / (1 - w)))) := by
    have h := exp_series_shift m (-y * w) (1 - w) hw1.ne'
    rw [neg_mul, neg_div] at h
    refine h.congr_fun fun k ↦ ?_
    rw [← neg_mul, mul_pow]; ring
  have outerg : HasSum (fun k ↦ |y| ^ k / (k.factorial : ℝ) * |w| ^ k *
      (1 / (1 - |w|) ^ (m + k + 1))) (1 / (1 - |w|) ^ (m + 1) * exp (|y| * |w| / (1 - |w|))) := by
    have h := exp_series_shift m (|y| * |w|) (1 - |w|) haw1.ne'
    refine h.congr_fun fun k ↦ ?_
    rw [mul_pow]; ring
  have hg : Summable g := by
    refine (summable_prod_of_nonneg fun q ↦ by simp only [g, lagF]; positivity).mpr ⟨fun k ↦ (innerg k).summable, ?_⟩
    have : (fun k ↦ ∑' j, g (k, j)) = fun k ↦ |y| ^ k / (k.factorial : ℝ) * |w| ^ k *
        (1 / (1 - |w|) ^ (m + k + 1)) := funext fun k ↦ (innerg k).tsum_eq
    rw [this]; exact outerg.summable
  have hf : Summable f := by
    refine Summable.of_norm_bounded hg fun q ↦ le_of_eq ?_
    simp only [f, g, lagF, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, Nat.abs_cast]
  have htot := hf.hasSum.prod_fiberwise inner
  have hS := htot.unique outer
  have h1 := hasSum_antidiagonal hf.hasSum
  rw [hS] at h1
  refine h1.congr_fun fun n ↦ ?_
  exact (laguerre_antidiagonal m n y w).symm

/-! ### Weber's integral -/

theorem besselTerm_mul (c : ℝ) (m p : ℕ) (k r : ℝ) :
    r ^ (m + 1) * exp (-c * r ^ 2) * besselTerm m (k * r) p =
      ((-1) ^ p * (k / 2) ^ (2 * p + m) / ((p.factorial : ℝ) * ((p + m).factorial : ℝ))) *
        (r ^ (2 * (p + m) + 1) * exp (-c * r ^ 2)) := by
  unfold besselTerm
  rw [show 2 * (p + m) + 1 = (2 * p + m) + (m + 1) by ring, pow_add r (2 * p + m) (m + 1),
    div_pow (k * r), mul_pow k r, div_pow k]
  ring

/-- Weber's integral `∫_0^∞ r^{m+1} e^{-c r^2} J_m(k r) dr = (2c)^{-m-1} k^m e^{-k^2/(4c)}`. -/
theorem weber (m : ℕ) {c : ℝ} (hc : 0 < c) (k : ℝ) :
    ∫ r in Ioi (0 : ℝ), r ^ (m + 1) * exp (-c * r ^ 2) * besselJ m (k * r) =
      k ^ m / (2 * c) ^ (m + 1) * exp (-(k ^ 2 / (4 * c))) := by
  set a : ℕ → ℝ := fun p ↦ (-1) ^ p * (k / 2) ^ (2 * p + m) /
    ((p.factorial : ℝ) * ((p + m).factorial : ℝ)) with ha
  have hF : ∀ p, (fun r ↦ r ^ (m + 1) * exp (-c * r ^ 2) * besselTerm m (k * r) p) =
      fun r ↦ a p * (r ^ (2 * (p + m) + 1) * exp (-c * r ^ 2)) :=
    fun p ↦ funext fun r ↦ besselTerm_mul c m p k r
  have hint : ∀ p, Integrable (fun r ↦ r ^ (m + 1) * exp (-c * r ^ 2) * besselTerm m (k * r) p)
      (volume.restrict (Ioi 0)) := fun p ↦ by
    rw [hF p]; exact (moment_integrableOn (p + m) hc).const_mul _
  have hval : ∀ p, ∫ r in Ioi (0 : ℝ), r ^ (m + 1) * exp (-c * r ^ 2) * besselTerm m (k * r) p =
      (k / 2) ^ m / (2 * c ^ (m + 1)) * ((-(k ^ 2 / (4 * c))) ^ p / (p.factorial : ℝ)) := by
    intro p
    rw [hF p, integral_const_mul, moment_integral _ hc]
    simp only [ha]
    have h1 : (0 : ℝ) < (p + m).factorial := by exact_mod_cast (p + m).factorial_pos
    have h2 : (0 : ℝ) < p.factorial := by exact_mod_cast p.factorial_pos
    have e1 : (-(k ^ 2 / (4 * c))) ^ p = (-1) ^ p * (k ^ 2) ^ p / (4 ^ p * c ^ p) := by
      rw [neg_pow, div_pow, mul_pow]; ring
    have e2 : (k / 2) ^ (2 * p + m) = (k ^ 2) ^ p * k ^ m / (4 ^ p * 2 ^ m) := by
      rw [div_pow, pow_add, pow_mul, pow_add, pow_mul]; norm_num
    have e3 : c ^ (p + m + 1) = c ^ p * c ^ (m + 1) := by ring
    rw [e1, e2, e3, div_pow]
    field_simp
  have hnorm : ∀ p, ∫ r in Ioi (0 : ℝ), ‖r ^ (m + 1) * exp (-c * r ^ 2) * besselTerm m (k * r) p‖ =
      (|k| / 2) ^ m / (2 * c ^ (m + 1)) * ((k ^ 2 / (4 * c)) ^ p / (p.factorial : ℝ)) := by
    intro p
    have : ∀ r ∈ Ioi (0 : ℝ), ‖r ^ (m + 1) * exp (-c * r ^ 2) * besselTerm m (k * r) p‖ =
        |a p| * (r ^ (2 * (p + m) + 1) * exp (-c * r ^ 2)) := by
      intro r hr
      have hr0 : (0 : ℝ) < r := hr
      rw [besselTerm_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (show 0 ≤ r ^ (2 * (p + m) + 1) * exp (-c * r ^ 2) by positivity)]
    rw [setIntegral_congr_fun measurableSet_Ioi this, integral_const_mul, moment_integral _ hc]
    simp only [ha]
    have h1 : (0 : ℝ) < (p + m).factorial := by exact_mod_cast (p + m).factorial_pos
    have h2 : (0 : ℝ) < p.factorial := by exact_mod_cast p.factorial_pos
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_div,
      abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos (mul_pos h2 h1)]
    have e1 : (k ^ 2 / (4 * c)) ^ p = (k ^ 2) ^ p / (4 ^ p * c ^ p) := by
      rw [div_pow, mul_pow]
    have e2 : (|k| / 2) ^ (2 * p + m) = (k ^ 2) ^ p * |k| ^ m / (4 ^ p * 2 ^ m) := by
      rw [div_pow, pow_add, pow_mul, pow_add, pow_mul, sq_abs]; norm_num
    have e3 : c ^ (p + m + 1) = c ^ p * c ^ (m + 1) := by ring
    rw [e1, e2, e3, div_pow]
    field_simp
  have hsum : Summable fun p ↦ ∫ r in Ioi (0 : ℝ),
      ‖r ^ (m + 1) * exp (-c * r ^ 2) * besselTerm m (k * r) p‖ := by
    simp only [hnorm]
    exact (hasSum_exp_real (k ^ 2 / (4 * c))).summable.mul_left _
  have h := integral_tsum_of_summable_integral_norm hint hsum
  have hJ : (fun r ↦ ∑' p, r ^ (m + 1) * exp (-c * r ^ 2) * besselTerm m (k * r) p) =
      fun r ↦ r ^ (m + 1) * exp (-c * r ^ 2) * besselJ m (k * r) := by
    funext r; rw [tsum_mul_left]; rfl
  rw [hJ] at h
  rw [← h]
  simp only [hval]
  rw [tsum_mul_left, ← (hasSum_exp_real (-(k ^ 2 / (4 * c)))).tsum_eq]
  rw [div_pow, mul_pow]
  field_simp
  ring

/-! ### Uniqueness of power series coefficients -/

theorem coeff_unique {a b : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (G : ℝ → ℝ)
    (ha : ∀ w, |w| < ρ → HasSum (fun n ↦ a n * w ^ n) (G w))
    (hb : ∀ w, |w| < ρ → HasSum (fun n ↦ b n * w ^ n) (G w)) : a = b := by
  have rad : ∀ c : ℕ → ℝ, (∀ w, |w| < ρ → HasSum (fun n ↦ c n * w ^ n) (G w)) →
      ENNReal.ofReal ρ ≤ (FormalMultilinearSeries.ofScalars ℝ c).radius := by
    intro c hc
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr' : (r : ℝ) < ρ := by
      have := (ENNReal.coe_lt_ofReal).mp hr  -- placeholder
      exact this
    refine FormalMultilinearSeries.le_radius_of_tendsto _ (l := 0) ?_
    have h := (hc r (by rw [NNReal.abs_eq]; exact hr')).summable.tendsto_atTop_zero
    have h2 := h.norm
    rw [norm_zero] at h2
    refine h2.congr fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Real.norm_eq_abs (r : ℝ),
      NNReal.abs_eq]
  have hpos : ∀ c : ℕ → ℝ, (∀ w, |w| < ρ → HasSum (fun n ↦ c n * w ^ n) (G w)) →
      HasFPowerSeriesAt G (FormalMultilinearSeries.ofScalars ℝ c) 0 := by
    intro c hc
    have hR := rad c hc
    have h0 : 0 < (FormalMultilinearSeries.ofScalars ℝ c).radius :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hρ) hR
    have h := ((FormalMultilinearSeries.ofScalars ℝ c).hasFPowerSeriesOnBall h0).hasFPowerSeriesAt
    refine h.congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with w hw
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hw
    rw [FormalMultilinearSeries.sum]
    rw [← (hc w hw).tsum_eq]
    congr 1; funext n
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have he := (hpos a ha).eq_formalMultilinearSeries (hpos b hb)
  exact FormalMultilinearSeries.ofScalars_series_injective (𝕜 := ℝ) ℝ he

/-! ### Laguerre bounds -/

theorem continuous_laguerre (m n : ℕ) : Continuous (laguerre m n : ℝ → ℝ) := by
  unfold laguerre; fun_prop

theorem abs_laguerre_le (m n : ℕ) {y : ℝ} (hy : 0 ≤ y) : |laguerre m n y| ≤ laguerre m n (-y) := by
  unfold laguerre
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_))
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
    abs_pow, abs_of_nonneg hy, Nat.abs_cast, neg_pow y k]
  have h1 : ((-1 : ℝ)) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  calc ((n + m).choose (n - k) : ℝ) * y ^ k / (k.factorial : ℝ) =
      ((-1 : ℝ) ^ k * (-1) ^ k) * (((n + m).choose (n - k) : ℝ) * y ^ k / (k.factorial : ℝ)) := by
        rw [h1, one_mul]
    _ = _ := by ring

/-! ### The Hankel integrand and its domination -/

/-- The integrand of Lemma S4.1, `r^m e^{-ξ r^2} L_n^{(m)}(2ξ r^2) J_m(k r) r`. -/
noncomputable def hankelIntegrand (m n : ℕ) (ξ k r : ℝ) : ℝ :=
  r ^ m * exp (-ξ * r ^ 2) * laguerre m n (2 * ξ * r ^ 2) * besselJ m (k * r) * r

theorem continuous_hankelIntegrand (m n : ℕ) (ξ k : ℝ) :
    Continuous (hankelIntegrand m n ξ k) := by
  have h1 := continuous_laguerre m n
  have h2 := continuous_besselJ m
  unfold hankelIntegrand
  fun_prop

/-- The dominating factor. -/
noncomputable def domC (m : ℕ) (ξ k r : ℝ) : ℝ :=
  r ^ (m + 1) * exp (-ξ * r ^ 2) * ((|k * r| / 2) ^ m / (m.factorial : ℝ) * exp |k * r|)

theorem abs_hankelIntegrand_le (m n : ℕ) (ξ k w : ℝ) {r : ℝ} (hξ : 0 ≤ ξ) (hr : 0 ≤ r) :
    |hankelIntegrand m n ξ k r * w ^ n| ≤
      domC m ξ k r * (laguerre m n (-(2 * ξ * r ^ 2)) * |w| ^ n) := by
  have e : hankelIntegrand m n ξ k r * w ^ n = (r ^ (m + 1) * exp (-ξ * r ^ 2)) *
      besselJ m (k * r) * (laguerre m n (2 * ξ * r ^ 2) * w ^ n) := by
    unfold hankelIntegrand; ring
  have h0 : 0 ≤ r ^ (m + 1) * exp (-ξ * r ^ 2) := by positivity
  rw [e, abs_mul, abs_mul, abs_of_nonneg h0, abs_mul (laguerre m n _), abs_pow]
  unfold domC
  have hJ := abs_besselJ_le_exp m (k * r)
  have hL := abs_laguerre_le m n (show 0 ≤ 2 * ξ * r ^ 2 by positivity)
  gcongr

theorem continuous_domC (m : ℕ) (ξ k : ℝ) : Continuous (domC m ξ k) := by
  unfold domC; fun_prop

theorem domC_hasSum (m : ℕ) (ξ k r : ℝ) {w : ℝ} (hw : |w| < 1) :
    HasSum (fun n ↦ domC m ξ k r * (laguerre m n (-(2 * ξ * r ^ 2)) * |w| ^ n))
      (domC m ξ k r * (1 / (1 - |w|) ^ (m + 1) * exp (2 * ξ * r ^ 2 * |w| / (1 - |w|)))) := by
  have h := (laguerre_hasSum m (-(2 * ξ * r ^ 2)) (w := |w|) (by rwa [abs_abs])).mul_left
    (domC m ξ k r)
  convert h using 3
  ring_nf

theorem mul_le_sq_add (ξ k r : ℝ) (hξ : 0 < ξ) :
    |k| * r ≤ ξ * r ^ 2 / 6 + 3 * k ^ 2 / (2 * ξ) := by
  have h := sq_nonneg (ξ * r - 3 * |k|)
  have hk : |k| ^ 2 = k ^ 2 := sq_abs k
  rw [div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith

theorem dom_integrable (m : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (k : ℝ) {w : ℝ} (hw : |w| ≤ 1 / 4) :
    IntegrableOn (fun r ↦ domC m ξ k r * (1 / (1 - |w|) ^ (m + 1) *
      exp (2 * ξ * r ^ 2 * |w| / (1 - |w|)))) (Ioi 0) := by
  have hw1 : 0 < 1 - |w| := by linarith
  set K : ℝ := (|k| / 2) ^ m / (m.factorial : ℝ) * (1 / (1 - |w|) ^ (m + 1)) *
    exp (3 * k ^ 2 / (2 * ξ)) with hK
  have hint := (moment_integrableOn m (c := ξ / 6) (by positivity)).const_mul K
  refine hint.mono' ?_ ?_
  · exact (by
      have := continuous_domC m ξ k
      fun_prop : Continuous fun r ↦ domC m ξ k r * (1 / (1 - |w|) ^ (m + 1) *
        exp (2 * ξ * r ^ 2 * |w| / (1 - |w|)))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr ↦ ?_)
    have hr0 : (0 : ℝ) < r := hr
    have hm : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold domC; positivity)]
    unfold domC
    rw [abs_mul, abs_of_pos hr0, hK]
    have hexp : exp (-ξ * r ^ 2) * exp (|k| * r) * exp (2 * ξ * r ^ 2 * |w| / (1 - |w|)) ≤
        exp (3 * k ^ 2 / (2 * ξ)) * exp (-(ξ / 6) * r ^ 2) := by
      rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
      have h1 := mul_le_sq_add ξ k r hξ
      have h2 : 2 * ξ * r ^ 2 * |w| / (1 - |w|) ≤ 2 / 3 * (ξ * r ^ 2) := by
        rw [div_le_iff₀ hw1]
        have : 0 ≤ ξ * r ^ 2 := by positivity
        nlinarith
      linarith
    have e1 : r ^ (m + 1) * exp (-ξ * r ^ 2) * ((|k| * r / 2) ^ m / (m.factorial : ℝ) *
        exp (|k| * r)) * (1 / (1 - |w|) ^ (m + 1) * exp (2 * ξ * r ^ 2 * |w| / (1 - |w|))) =
        (|k| / 2) ^ m / (m.factorial : ℝ) * (1 / (1 - |w|) ^ (m + 1)) * r ^ (2 * m + 1) *
          (exp (-ξ * r ^ 2) * exp (|k| * r) * exp (2 * ξ * r ^ 2 * |w| / (1 - |w|))) := by
      rw [show |k| * r / 2 = (|k| / 2) * r by ring, mul_pow]; ring
    rw [e1]
    have e2 : (|k| / 2) ^ m / (m.factorial : ℝ) * (1 / (1 - |w|) ^ (m + 1)) *
        exp (3 * k ^ 2 / (2 * ξ)) * (r ^ (2 * m + 1) * exp (-(ξ / 6) * r ^ 2)) =
        (|k| / 2) ^ m / (m.factorial : ℝ) * (1 / (1 - |w|) ^ (m + 1)) * r ^ (2 * m + 1) *
          (exp (3 * k ^ 2 / (2 * ξ)) * exp (-(ξ / 6) * r ^ 2)) := by ring
    rw [e2]
    gcongr

theorem hankelIntegrand_integrable (m n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (k : ℝ) :
    IntegrableOn (hankelIntegrand m n ξ k) (Ioi 0) := by
  have hq : |(1 : ℝ) / 4| = 1 / 4 := abs_of_pos (by norm_num)
  have hd := (dom_integrable m hξ k (w := 1 / 4) (by rw [hq])).const_mul ((4 : ℝ) ^ n)
  simp only [hq] at hd
  refine hd.mono' (continuous_hankelIntegrand m n ξ k).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr ↦ ?_)
  have hr0 : (0 : ℝ) < r := hr
  have h1 := abs_hankelIntegrand_le m n ξ k (1 / 4) hξ.le hr0.le
  have hs := domC_hasSum m ξ k r (w := 1 / 4) (by rw [hq]; norm_num)
  simp only [hq] at hs h1
  have h2 := hs.summable.le_tsum n (fun i _ ↦ by
    have : 0 ≤ domC m ξ k r := by unfold domC; positivity
    have : 0 ≤ laguerre m i (-(2 * ξ * r ^ 2)) :=
      (abs_nonneg _).trans (abs_laguerre_le m i (by positivity))
    positivity)
  rw [hs.tsum_eq] at h2
  rw [abs_mul, abs_pow, abs_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)] at h1
  rw [Real.norm_eq_abs]
  have h5 : (4 : ℝ) ^ n * (1 / 4) ^ n = 1 := by rw [← mul_pow]; norm_num
  calc |hankelIntegrand m n ξ k r| = 4 ^ n * (|hankelIntegrand m n ξ k r| * (1 / 4) ^ n) := by
        rw [mul_comm (|_|), ← mul_assoc, h5, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)

/-! ### Lemma S4.1 -/

/-- The Hankel integral of Lemma S4.1. -/
noncomputable def hankelInt (m n : ℕ) (ξ k : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), hankelIntegrand m n ξ k r

/-- Generating function of the integrals of Lemma S4.1: for `|w| < 1/4`,
`∑_n I_n w^n = (1-w)^{-m-1} ∫_0^∞ r^{m+1} e^{-c(w) r^2} J_m(k r) dr`, `c(w) = ξ (1+w)/(1-w)`. -/
theorem hankelInt_hasSum (m : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (k : ℝ) {w : ℝ} (hw : |w| < 1 / 4) :
    HasSum (fun n ↦ hankelInt m n ξ k * w ^ n)
      (1 / (1 - w) ^ (m + 1) * (k ^ m / (2 * (ξ * (1 + w) / (1 - w))) ^ (m + 1) *
        exp (-(k ^ 2 / (4 * (ξ * (1 + w) / (1 - w))))))) := by
  have hw' : |w| < 1 := by linarith
  have hw1 : 0 < 1 - w := by have := le_abs_self w; linarith
  have hw2 : 0 < 1 + w := by have := neg_abs_le w; linarith
  have hc : 0 < ξ * (1 + w) / (1 - w) := by positivity
  set c := ξ * (1 + w) / (1 - w) with hcdef
  have h := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun n r ↦ hankelIntegrand m n ξ k r * w ^ n)
    (f := fun r ↦ 1 / (1 - w) ^ (m + 1) * (r ^ (m + 1) * exp (-c * r ^ 2) * besselJ m (k * r)))
    (fun n r ↦ domC m ξ k r * (laguerre m n (-(2 * ξ * r ^ 2)) * |w| ^ n))
    (fun n ↦ ((continuous_hankelIntegrand m n ξ k).mul continuous_const).aestronglyMeasurable)
    (fun n ↦ (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr ↦ by
      rw [Real.norm_eq_abs]; exact abs_hankelIntegrand_le m n ξ k w hξ.le (le_of_lt hr)))
    (Eventually.of_forall fun r ↦ (domC_hasSum m ξ k r hw').summable)
    (by
      have : (fun r ↦ ∑' n, domC m ξ k r * (laguerre m n (-(2 * ξ * r ^ 2)) * |w| ^ n)) =
          fun r ↦ domC m ξ k r * (1 / (1 - |w|) ^ (m + 1) *
            exp (2 * ξ * r ^ 2 * |w| / (1 - |w|))) :=
        funext fun r ↦ (domC_hasSum m ξ k r hw').tsum_eq
      rw [this]
      exact dom_integrable m hξ k hw.le)
    (Eventually.of_forall fun r ↦ by
      have hl := (laguerre_hasSum m (2 * ξ * r ^ 2) hw').mul_left
        (r ^ m * exp (-ξ * r ^ 2) * besselJ m (k * r) * r)
      convert hl using 1
      · funext n; unfold hankelIntegrand; ring
      · have he : exp (-c * r ^ 2) = exp (-ξ * r ^ 2) * exp (-(2 * ξ * r ^ 2 * w / (1 - w))) := by
          rw [← exp_add, hcdef]; congr 1; field_simp; ring
        rw [he]; ring)
  simp only [integral_mul_const] at h
  rw [integral_const_mul, weber m hc k] at h
  exact h

/-- **Lemma S4.1.** For `m, n ∈ ℕ₀`, `ξ > 0` and every real `k`,
`∫_0^∞ r^m e^{-ξ r^2} L_n^{(m)}(2ξ r^2) J_m(k r) r dr
  = (-1)^n (2ξ)^{-m-1} k^m e^{-k^2/(4ξ)} L_n^{(m)}(k^2/(2ξ))`. -/
theorem hankel_laguerre (m n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (k : ℝ) :
    ∫ r in Ioi (0 : ℝ), r ^ m * exp (-ξ * r ^ 2) * laguerre m n (2 * ξ * r ^ 2) *
        besselJ m (k * r) * r =
      (-1) ^ n * (k ^ m / (2 * ξ) ^ (m + 1)) * exp (-(k ^ 2 / (4 * ξ))) *
        laguerre m n (k ^ 2 / (2 * ξ)) := by
  have key := coeff_unique (a := fun n ↦ hankelInt m n ξ k)
    (b := fun n ↦ (-1) ^ n * (k ^ m / (2 * ξ) ^ (m + 1)) * exp (-(k ^ 2 / (4 * ξ))) *
        laguerre m n (k ^ 2 / (2 * ξ))) (ρ := 1 / 4) (by norm_num)
    (fun w ↦ 1 / (1 - w) ^ (m + 1) * (k ^ m / (2 * (ξ * (1 + w) / (1 - w))) ^ (m + 1) *
        exp (-(k ^ 2 / (4 * (ξ * (1 + w) / (1 - w)))))))
    (fun w hw ↦ hankelInt_hasSum m hξ k hw)
    (fun w hw ↦ by
      have hw' : |-w| < 1 := by rw [abs_neg]; linarith
      have hw1 : 0 < 1 - w := by have := le_abs_self w; linarith
      have hw2 : 0 < 1 + w := by have := neg_abs_le w; linarith
      have hl := (laguerre_hasSum m (k ^ 2 / (2 * ξ)) hw').mul_left
        ((k ^ m / (2 * ξ) ^ (m + 1)) * exp (-(k ^ 2 / (4 * ξ))))
      convert hl using 1
      · funext n; rw [neg_pow w n]; ring
      · have he : exp (-(k ^ 2 / (4 * (ξ * (1 + w) / (1 - w))))) = exp (-(k ^ 2 / (4 * ξ))) *
            exp (-(k ^ 2 / (2 * ξ) * -w / (1 - -w))) := by
          rw [← exp_add]; congr 1
          rw [sub_neg_eq_add]
          have h1 : (1 + w) ≠ 0 := hw2.ne'
          have h2 : (1 - w) ≠ 0 := hw1.ne'
          have h3 : ξ ≠ 0 := hξ.ne'
          field_simp
          ring
        rw [he, show 2 * (ξ * (1 + w) / (1 - w)) = 2 * ξ * (1 + w) / (1 - w) by ring, div_pow,
          mul_pow, sub_neg_eq_add, add_comm 1 w]
        field_simp)
  exact congrFun key n

/-- **Equation (hankelrefit).** The `m`-th order Hankel transform
`𝓗_m{Ṽ}(ρ) = 2π ∫_0^∞ Ṽ(r) J_m(2πρ r) r dr` of the refitted radial function
`Ṽ(r) = r^m e^{-ξ r^2} ∑_{n ≤ n_m} λ_n L_n^{(m)}(2ξ r^2)` is
`2π (2ξ)^{-m-1} (2πρ)^m e^{-π²ρ²/ξ} ∑_n (-1)^n λ_n L_n^{(m)}(2π²ρ²/ξ)`. -/
theorem hankel_refitV (m nm : ℕ) (lam : ℕ → ℝ) {ξ : ℝ} (hξ : 0 < ξ) (ρ : ℝ) :
    2 * π * ∫ r in Ioi (0 : ℝ), refitV m ξ nm lam r * besselJ m (2 * π * ρ * r) * r =
      2 * π * (1 / (2 * ξ) ^ (m + 1)) * (2 * π * ρ) ^ m * exp (-(π ^ 2 * ρ ^ 2 / ξ)) *
        ∑ n ∈ Finset.range (nm + 1), (-1) ^ n * lam n * laguerre m n (2 * π ^ 2 * ρ ^ 2 / ξ) := by
  have e : (fun r ↦ refitV m ξ nm lam r * besselJ m (2 * π * ρ * r) * r) =
      fun r ↦ ∑ n ∈ Finset.range (nm + 1), lam n * hankelIntegrand m n ξ (2 * π * ρ) r := by
    funext r
    unfold refitV hankelIntegrand
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [neg_mul]; ring
  rw [e, integral_finsetSum _ fun n _ ↦ (hankelIntegrand_integrable m n hξ _).const_mul _]
  simp only [integral_const_mul]
  have h : ∀ n, ∫ r in Ioi (0 : ℝ), hankelIntegrand m n ξ (2 * π * ρ) r =
      (-1) ^ n * ((2 * π * ρ) ^ m / (2 * ξ) ^ (m + 1)) * exp (-((2 * π * ρ) ^ 2 / (4 * ξ))) *
        laguerre m n ((2 * π * ρ) ^ 2 / (2 * ξ)) := fun n ↦ hankel_laguerre m n hξ (2 * π * ρ)
  simp only [h]
  have e1 : (2 * π * ρ) ^ 2 / (4 * ξ) = π ^ 2 * ρ ^ 2 / ξ := by field_simp; ring
  have e2 : (2 * π * ρ) ^ 2 / (2 * ξ) = 2 * π ^ 2 * ρ ^ 2 / ξ := by field_simp
  rw [e1, e2, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-! ### Orthogonality of the Laguerre functions in `L²((0,∞), r dr)` -/

/-- The moments `∫_0^∞ r^{2(m+j)+1} e^{-2ξ r^2} L_n^{(m)}(2ξ r^2) dr`. -/
noncomputable def lagMomentIntegrand (m n j : ℕ) (ξ r : ℝ) : ℝ :=
  r ^ (2 * (m + j) + 1) * exp (-(2 * ξ) * r ^ 2) * laguerre m n (2 * ξ * r ^ 2)

theorem lagMomentIntegrand_eq (m n j : ℕ) (ξ r : ℝ) :
    lagMomentIntegrand m n j ξ r = ∑ k ∈ Finset.range (n + 1),
      ((-1) ^ k * ((n + m).choose (n - k) : ℝ) * (2 * ξ) ^ k / (k.factorial : ℝ)) *
        (r ^ (2 * (m + j + k) + 1) * exp (-(2 * ξ) * r ^ 2)) := by
  unfold lagMomentIntegrand laguerre
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow, ← pow_mul, show 2 * (m + j + k) + 1 = (2 * (m + j) + 1) + 2 * k by ring, pow_add]
  ring

theorem lagMoment_integrable (m n j : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    IntegrableOn (lagMomentIntegrand m n j ξ) (Ioi 0) := by
  have e : lagMomentIntegrand m n j ξ = fun r ↦ ∑ k ∈ Finset.range (n + 1),
      ((-1) ^ k * ((n + m).choose (n - k) : ℝ) * (2 * ξ) ^ k / (k.factorial : ℝ)) *
        (r ^ (2 * (m + j + k) + 1) * exp (-(2 * ξ) * r ^ 2)) :=
    funext fun r ↦ lagMomentIntegrand_eq m n j ξ r
  rw [e]
  exact integrable_finsetSum _ fun k _ ↦
    (moment_integrableOn (m + j + k) (by positivity : (0 : ℝ) < 2 * ξ)).const_mul _

theorem lagMoment_hasSum (m j : ℕ) {ξ : ℝ} (hξ : 0 < ξ) {w : ℝ} (hw : |w| < 1 / 4) :
    HasSum (fun n ↦ (∫ r in Ioi (0 : ℝ), lagMomentIntegrand m n j ξ r) * w ^ n)
      ((m + j).factorial / (2 * (2 * ξ) ^ (m + j + 1)) * (1 - w) ^ j) := by
  have hw' : |w| < 1 := by linarith
  have hw1 : 0 < 1 - w := by have := le_abs_self w; linarith
  have haw1 : 0 < 1 - |w| := by linarith
  have hc : 0 < 2 * ξ / (1 - w) := by positivity
  have hint := ((moment_integrableOn (m + j) (c := ξ) hξ).const_mul (1 / (1 - |w|) ^ (m + 1)))
  have h := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun n r ↦ lagMomentIntegrand m n j ξ r * w ^ n)
    (f := fun r ↦ 1 / (1 - w) ^ (m + 1) *
      (r ^ (2 * (m + j) + 1) * exp (-(2 * ξ / (1 - w)) * r ^ 2)))
    (fun n r ↦ r ^ (2 * (m + j) + 1) * exp (-(2 * ξ) * r ^ 2) *
      (laguerre m n (-(2 * ξ * r ^ 2)) * |w| ^ n))
    (fun n ↦ (((lagMoment_integrable m n j hξ).1).mul_const _))
    (fun n ↦ (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr ↦ by
      have hr0 : (0 : ℝ) < r := hr
      unfold lagMomentIntegrand
      rw [Real.norm_eq_abs, mul_assoc, abs_mul,
        abs_of_nonneg (show 0 ≤ r ^ (2 * (m + j) + 1) * exp (-(2 * ξ) * r ^ 2) by positivity),
        abs_mul, abs_pow]
      have hL := abs_laguerre_le m n (show 0 ≤ 2 * ξ * r ^ 2 by positivity)
      gcongr))
    (Eventually.of_forall fun r ↦
      ((laguerre_hasSum m (-(2 * ξ * r ^ 2)) (w := |w|) (by rwa [abs_abs])).mul_left _).summable)
    (by
      have : (fun r ↦ ∑' n, r ^ (2 * (m + j) + 1) * exp (-(2 * ξ) * r ^ 2) *
          (laguerre m n (-(2 * ξ * r ^ 2)) * |w| ^ n)) = fun r ↦
          r ^ (2 * (m + j) + 1) * exp (-(2 * ξ) * r ^ 2) *
            (1 / (1 - |w|) ^ (m + 1) * exp (-(-(2 * ξ * r ^ 2) * |w| / (1 - |w|)))) :=
        funext fun r ↦ ((laguerre_hasSum m (-(2 * ξ * r ^ 2)) (w := |w|)
          (by rwa [abs_abs])).mul_left _).tsum_eq
      rw [this]
      refine hint.mono' (by fun_prop : Continuous fun r : ℝ ↦ r ^ (2 * (m + j) + 1) *
          exp (-(2 * ξ) * r ^ 2) * (1 / (1 - |w|) ^ (m + 1) *
            exp (-(-(2 * ξ * r ^ 2) * |w| / (1 - |w|))))).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr ↦ ?_)
      have hr0 : (0 : ℝ) < r := hr
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have he : exp (-(2 * ξ) * r ^ 2) * exp (-(-(2 * ξ * r ^ 2) * |w| / (1 - |w|))) ≤
          exp (-ξ * r ^ 2) := by
        rw [← exp_add, exp_le_exp]
        have h2 : 2 * ξ * r ^ 2 * |w| / (1 - |w|) ≤ ξ * r ^ 2 := by
          rw [div_le_iff₀ haw1]
          have : 0 ≤ ξ * r ^ 2 := by positivity
          nlinarith
        have : -(-(2 * ξ * r ^ 2) * |w| / (1 - |w|)) = 2 * ξ * r ^ 2 * |w| / (1 - |w|) := by ring
        rw [this]; linarith
      calc r ^ (2 * (m + j) + 1) * exp (-(2 * ξ) * r ^ 2) *
            (1 / (1 - |w|) ^ (m + 1) * exp (-(-(2 * ξ * r ^ 2) * |w| / (1 - |w|)))) =
          1 / (1 - |w|) ^ (m + 1) * r ^ (2 * (m + j) + 1) *
            (exp (-(2 * ξ) * r ^ 2) * exp (-(-(2 * ξ * r ^ 2) * |w| / (1 - |w|)))) := by ring
        _ ≤ 1 / (1 - |w|) ^ (m + 1) * r ^ (2 * (m + j) + 1) * exp (-ξ * r ^ 2) := by gcongr
        _ = _ := by ring)
    (Eventually.of_forall fun r ↦ by
      have hl := (laguerre_hasSum m (2 * ξ * r ^ 2) hw').mul_left
        (r ^ (2 * (m + j) + 1) * exp (-(2 * ξ) * r ^ 2))
      convert hl using 1
      · funext n; unfold lagMomentIntegrand; ring
      · have he : exp (-(2 * ξ / (1 - w)) * r ^ 2) =
            exp (-(2 * ξ) * r ^ 2) * exp (-(2 * ξ * r ^ 2 * w / (1 - w))) := by
          rw [← exp_add]; congr 1; field_simp; ring
        rw [he]; ring)
  simp only [integral_mul_const] at h
  rw [integral_const_mul, moment_integral _ hc] at h
  convert h using 1
  rw [div_pow, show m + j + 1 = (m + 1) + j by ring, pow_add (1 - w)]
  field_simp
  ring

theorem lagMoment_eq (m n j : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∫ r in Ioi (0 : ℝ), lagMomentIntegrand m n j ξ r =
      (m + j).factorial / (2 * (2 * ξ) ^ (m + j + 1)) * ((-1) ^ n * (j.choose n : ℝ)) := by
  have key := coeff_unique (a := fun n ↦ ∫ r in Ioi (0 : ℝ), lagMomentIntegrand m n j ξ r)
    (b := fun n ↦ (m + j).factorial / (2 * (2 * ξ) ^ (m + j + 1)) * ((-1) ^ n * (j.choose n : ℝ)))
    (ρ := 1 / 4) (by norm_num)
    (fun w ↦ (m + j).factorial / (2 * (2 * ξ) ^ (m + j + 1)) * (1 - w) ^ j)
    (fun w hw ↦ lagMoment_hasSum m j hξ hw)
    (fun w _ ↦ by
      have hs : HasSum (fun n ↦ (m + j).factorial / (2 * (2 * ξ) ^ (m + j + 1)) *
          ((-1) ^ n * (j.choose n : ℝ)) * w ^ n) (∑ n ∈ Finset.range (j + 1),
            (m + j).factorial / (2 * (2 * ξ) ^ (m + j + 1)) * ((-1) ^ n * (j.choose n : ℝ)) *
              w ^ n) :=
        hasSum_sum_of_ne_finset_zero fun n hn ↦ by
          rw [Finset.mem_range, not_lt] at hn
          rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      convert hs using 1
      rw [sub_eq_neg_add, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [one_pow, mul_one, neg_pow]; ring)
  exact congrFun key n

/-- The Laguerre functions `r^m e^{-ξ r^2} L_n^{(m)}(2ξ r^2)`, `n ≥ 0`, are orthogonal in
`L²((0,∞), r dr)`. -/
theorem laguerre_orthogonal (m : ℕ) {ξ : ℝ} (hξ : 0 < ξ) {n n' : ℕ} (hn : n ≠ n') :
    ∫ r in Ioi (0 : ℝ), (r ^ m * exp (-ξ * r ^ 2) * laguerre m n (2 * ξ * r ^ 2)) *
      (r ^ m * exp (-ξ * r ^ 2) * laguerre m n' (2 * ξ * r ^ 2)) * r = 0 := by
  -- reduce to `n' < n`
  have main : ∀ n n' : ℕ, n' < n → ∫ r in Ioi (0 : ℝ),
      (r ^ m * exp (-ξ * r ^ 2) * laguerre m n (2 * ξ * r ^ 2)) *
        (r ^ m * exp (-ξ * r ^ 2) * laguerre m n' (2 * ξ * r ^ 2)) * r = 0 := by
    intro n n' hlt
    have e : (fun r ↦ (r ^ m * exp (-ξ * r ^ 2) * laguerre m n (2 * ξ * r ^ 2)) *
        (r ^ m * exp (-ξ * r ^ 2) * laguerre m n' (2 * ξ * r ^ 2)) * r) =
        fun r ↦ ∑ i ∈ Finset.range (n' + 1),
          ((-1) ^ i * ((n' + m).choose (n' - i) : ℝ) * (2 * ξ) ^ i / (i.factorial : ℝ)) *
            lagMomentIntegrand m n i ξ r := by
      funext r
      unfold lagMomentIntegrand
      have hl : laguerre m n' (2 * ξ * r ^ 2) = ∑ i ∈ Finset.range (n' + 1),
          (-1) ^ i * ((n' + m).choose (n' - i) : ℝ) * (2 * ξ * r ^ 2) ^ i / (i.factorial : ℝ) :=
        rfl
      rw [hl]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have he : exp (-(2 * ξ) * r ^ 2) = exp (-ξ * r ^ 2) * exp (-ξ * r ^ 2) := by
        rw [← exp_add]; ring_nf
      rw [he, mul_pow, ← pow_mul, show 2 * (m + i) + 1 = m + m + 2 * i + 1 by ring, pow_add,
        pow_add, pow_add]
      ring
    rw [e, integral_finsetSum _ fun i _ ↦ (lagMoment_integrable m n i hξ).const_mul _]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [integral_const_mul, lagMoment_eq m n i hξ,
      Nat.choose_eq_zero_of_lt (n := i) (k := n) (by rw [Finset.mem_range] at hi; omega)]
    simp
  rcases lt_or_gt_of_ne hn with h | h
  · exact (setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by ring).trans (main n' n h)
  · exact main n n' h

end DosProofs
