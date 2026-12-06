import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Tail of a lattice sum (Lemma S2.9)

The plane is `ℂ ≅ ℝ²` with its Euclidean norm and Lebesgue measure.

* `integral_Ioi_mul_exp_neg`: `∫_ρ^∞ t e^{-γt} dt = e^{-γρ}(ρ/γ + 1/γ²)`.
* `integral_radialTail`: `∫_{‖y‖ ≥ ρ} e^{-γ‖y‖} dy = 2π e^{-γρ}(ρ/γ + 1/γ²)`.
* `lattice_tail_finset`: the bound for any family of points whose translates of a set `Γ` are
  pairwise disjoint.
* `lattice_tail_sum`: **Lemma S2.9** for a lattice `Λ`, a unit cell `Γ` containing the origin and
  a shift `ξ`.
-/

namespace DosProofs

open MeasureTheory Set Filter Topology Function

theorem integral_Ioi_mul_exp_neg {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 ≤ ρ) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-(γ * t))) (Ioi ρ) ∧
      ∫ t in Ioi ρ, t * Real.exp (-(γ * t)) = Real.exp (-(γ * ρ)) * (ρ / γ + 1 / γ ^ 2) := by
  set F : ℝ → ℝ := fun t ↦ -(Real.exp (-(γ * t)) * (t / γ + 1 / γ ^ 2)) with hF
  have hderiv : ∀ x ∈ Ici ρ, HasDerivAt F (x * Real.exp (-(γ * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(γ * t))) (Real.exp (-(γ * x)) * (-(γ * 1))) x :=
      ((hasDerivAt_id x).const_mul γ).neg.exp
    have h2 : HasDerivAt (fun t : ℝ ↦ t / γ + 1 / γ ^ 2) (1 / γ) x :=
      ((hasDerivAt_id x).div_const γ).add_const (1 / γ ^ 2)
    have h3 := (h1.mul h2).neg
    convert h3 using 1
    field_simp
    ring
  have hpos : ∀ x ∈ Ioi ρ, 0 ≤ x * Real.exp (-(γ * x)) := fun x hx ↦
    mul_nonneg (hρ.trans (le_of_lt hx)) (Real.exp_pos _).le
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ γ * t) atTop atTop := tendsto_id.const_mul_atTop hγ
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hmul
    have h := ((h1.add h0).const_mul (1 / γ ^ 2)).neg
    simp only [add_zero, mul_zero, neg_zero] at h
    refine h.congr fun t ↦ ?_
    simp only [hF, Function.comp_apply, pow_one, pow_zero, one_mul]
    field_simp
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  simp [hF]

theorem integral_radialTail {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 ≤ ρ) :
    Integrable (fun y : ℂ ↦ (Ici ρ).indicator (fun t : ℝ ↦ Real.exp (-(γ * t))) ‖y‖) ∧
      ∫ y : ℂ, (Ici ρ).indicator (fun t : ℝ ↦ Real.exp (-(γ * t))) ‖y‖
        = 2 * Real.pi * (Real.exp (-(γ * ρ)) * (ρ / γ + 1 / γ ^ 2)) := by
  have hdim : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hfun : (fun t : ℝ ↦ t ^ (Module.finrank ℝ ℂ - 1)
        • (Ici ρ).indicator (fun t : ℝ ↦ Real.exp (-(γ * t))) t)
      = (Ici ρ).indicator (fun t : ℝ ↦ t * Real.exp (-(γ * t))) := by
    funext t
    rw [hdim]
    by_cases ht : t ∈ Ici ρ
    · rw [indicator_of_mem ht, indicator_of_mem ht]; simp
    · rw [indicator_of_notMem ht, indicator_of_notMem ht]; simp
  obtain ⟨hint0, -⟩ := integral_Ioi_mul_exp_neg hγ (le_refl (0 : ℝ))
  obtain ⟨-, hval⟩ := integral_Ioi_mul_exp_neg hγ hρ
  constructor
  · rw [integrable_fun_norm_addHaar (volume : Measure ℂ), hfun]
    exact hint0.indicator measurableSet_Ici
  · rw [integral_fun_norm_addHaar (volume : Measure ℂ), hfun,
      setIntegral_indicator measurableSet_Ici, hdim]
    have hball : (volume : Measure ℂ).real (Metric.ball 0 1) = Real.pi := by
      simp [Measure.real, Complex.volume_ball]
    have hset : ∫ t in Ioi 0 ∩ Ici ρ, t * Real.exp (-(γ * t))
        = ∫ t in Ioi ρ, t * Real.exp (-(γ * t)) := by
      rcases hρ.eq_or_lt with h | h
      · have hs : Ioi (0 : ℝ) ∩ Ici ρ = Ioi ρ := by
          ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ici]; constructor
          · rintro ⟨h1, -⟩; linarith
          · intro h1; exact ⟨by linarith, h1.le⟩
        rw [hs]
      · have hs : Ioi (0 : ℝ) ∩ Ici ρ = Ici ρ := by
          ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ici]; constructor
          · rintro ⟨-, h1⟩; exact h1
          · intro h1; exact ⟨by linarith, h1⟩
        rw [hs, integral_Ici_eq_integral_Ioi]
    rw [hball, hset, hval]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    ring

/-- The packing bound in the form used for both the tail and the whole sum: the hypothesis is
that every point of the cells `p i + Γ`, `i ∈ s`, has norm at least `r - d`. -/
theorem lattice_tail_finset_aux {ι : Type*} (p : ι → ℂ) {Γ : Set ℂ} (hΓ : MeasurableSet Γ)
    {d area : ℝ} (hd : ∀ y ∈ Γ, ‖y‖ ≤ d) (harea : 0 < area)
    (hvol : volume Γ = ENNReal.ofReal area)
    (hdisj : Pairwise (Disjoint on fun i ↦ (fun y ↦ p i + y) '' Γ))
    {γ r : ℝ} (hγ : 0 < γ) (hr : d ≤ r) (s : Finset ι) (hs : ∀ i ∈ s, ∀ y ∈ Γ, r - d ≤ ‖p i + y‖) :
    ∑ i ∈ s, Real.exp (-(γ * ‖p i‖))
      ≤ 2 * Real.pi * Real.exp (γ * d) / area * Real.exp (-(γ * (r - d)))
        * ((r - d) / γ + 1 / γ ^ 2) := by
  obtain ⟨hgint, hgval⟩ := integral_radialTail hγ (sub_nonneg.mpr hr)
  set g : ℂ → ℝ := fun y ↦ (Ici (r - d)).indicator (fun t : ℝ ↦ Real.exp (-(γ * t))) ‖y‖ with hg
  have hg0 : ∀ y, 0 ≤ g y := fun y ↦ indicator_nonneg (fun t _ ↦ (Real.exp_pos _).le) _
  set S : ι → Set ℂ := fun i ↦ (fun y ↦ p i + y) '' Γ with hS
  have hSmeas : ∀ i, MeasurableSet (S i) := fun i ↦ by
    simp only [hS, image_add_left]
    exact measurable_const_add _ hΓ
  have hSvol : ∀ i, volume (S i) = ENNReal.ofReal area := fun i ↦ by
    simp only [hS, image_add_left]
    rw [measure_preimage_add, hvol]
  have hcell : ∀ i ∈ s,
      Real.exp (-(γ * d)) * Real.exp (-(γ * ‖p i‖)) * area ≤ ∫ y in S i, g y := by
    intro i hi
    have h := setIntegral_ge_of_const_le_real (μ := volume) (f := g)
      (c := Real.exp (-(γ * (‖p i‖ + d)))) (hSmeas i)
      (by rw [hSvol]; exact ENNReal.ofReal_ne_top) ?_ hgint.integrableOn
    · rw [Measure.real, hSvol, ENNReal.toReal_ofReal harea.le] at h
      refine le_trans (le_of_eq ?_) h
      rw [← Real.exp_add]
      ring_nf
    · rintro _ ⟨y, hy, rfl⟩
      have hy' := hd y hy
      have h1 : ‖p i + y‖ ≤ ‖p i‖ + d := (norm_add_le _ _).trans (by linarith)
      have h2 : r - d ≤ ‖p i + y‖ := hs i hi y hy
      simp only [hg]
      rw [indicator_of_mem (mem_Ici.mpr h2)]
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h1 hγ.le))
  have hsum : ∑ i ∈ s, ∫ y in S i, g y ≤ ∫ y, g y := by
    rw [← integral_biUnion_finset s (fun i _ ↦ hSmeas i) (fun i _ j _ hij ↦ hdisj hij)
      (fun i _ ↦ hgint.integrableOn)]
    exact setIntegral_le_integral hgint (Eventually.of_forall hg0)
  have h1 : ∑ i ∈ s, Real.exp (-(γ * d)) * Real.exp (-(γ * ‖p i‖)) * area
      ≤ 2 * Real.pi * (Real.exp (-(γ * (r - d))) * ((r - d) / γ + 1 / γ ^ 2)) :=
    hgval ▸ (Finset.sum_le_sum hcell).trans hsum
  have hexp : Real.exp (γ * d) * Real.exp (-(γ * d)) = 1 := by
    rw [← Real.exp_add]; simp
  have h2 : ∑ i ∈ s, Real.exp (-(γ * ‖p i‖)) = Real.exp (γ * d) / area
      * ∑ i ∈ s, Real.exp (-(γ * d)) * Real.exp (-(γ * ‖p i‖)) * area := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h3 : Real.exp (γ * d) / area * (Real.exp (-(γ * d)) * Real.exp (-(γ * ‖p i‖)) * area)
        = Real.exp (γ * d) * Real.exp (-(γ * d)) * Real.exp (-(γ * ‖p i‖)) := by
      field_simp
    rw [h3, hexp, one_mul]
  rw [h2]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
  ring

/-- The packing bound: if the translates `p i + Γ` are pairwise disjoint, `Γ` lies in the closed
ball of radius `d` and has area `area`, then the sum of `e^{-γ‖p i‖}` over any finite set of
indices with `‖p i‖ ≥ r ≥ d` is at most
`2π e^{γd}/area · e^{-γ(r-d)} ((r-d)/γ + 1/γ²)`. -/
theorem lattice_tail_finset {ι : Type*} (p : ι → ℂ) {Γ : Set ℂ} (hΓ : MeasurableSet Γ)
    {d area : ℝ} (hd : ∀ y ∈ Γ, ‖y‖ ≤ d) (harea : 0 < area)
    (hvol : volume Γ = ENNReal.ofReal area)
    (hdisj : Pairwise (Disjoint on fun i ↦ (fun y ↦ p i + y) '' Γ))
    {γ r : ℝ} (hγ : 0 < γ) (hr : d ≤ r) (s : Finset ι) (hs : ∀ i ∈ s, r ≤ ‖p i‖) :
    ∑ i ∈ s, Real.exp (-(γ * ‖p i‖))
      ≤ 2 * Real.pi * Real.exp (γ * d) / area * Real.exp (-(γ * (r - d)))
        * ((r - d) / γ + 1 / γ ^ 2) := by
  refine lattice_tail_finset_aux p hΓ hd harea hvol hdisj hγ hr s fun i hi y hy ↦ ?_
  have h3 : ‖p i + y - y‖ ≤ ‖p i + y‖ + ‖y‖ := norm_sub_le _ _
  rw [add_sub_cancel_right] at h3
  linarith [hs i hi, hd y hy]

/-- The whole sum: if the translates `p i + Γ` are pairwise disjoint, `Γ` lies in the closed
ball of radius `d` and has area `area`, then `∑_i e^{-γ‖p i‖} ≤ 2π e^{γd}/(area γ²)`. -/
theorem lattice_sum_finset {ι : Type*} (p : ι → ℂ) {Γ : Set ℂ} (hΓ : MeasurableSet Γ)
    {d area : ℝ} (hd : ∀ y ∈ Γ, ‖y‖ ≤ d) (harea : 0 < area)
    (hvol : volume Γ = ENNReal.ofReal area)
    (hdisj : Pairwise (Disjoint on fun i ↦ (fun y ↦ p i + y) '' Γ))
    {γ : ℝ} (hγ : 0 < γ) (s : Finset ι) :
    ∑ i ∈ s, Real.exp (-(γ * ‖p i‖)) ≤ 2 * Real.pi * Real.exp (γ * d) / (area * γ ^ 2) := by
  have h := lattice_tail_finset_aux p hΓ hd harea hvol hdisj hγ le_rfl s
    fun i _ y _ ↦ by rw [sub_self]; exact norm_nonneg _
  refine h.trans (le_of_eq ?_)
  rw [sub_self, mul_zero, neg_zero, Real.exp_zero, zero_div, zero_add]
  field_simp

/-- **Sum over a uniformly discrete set.** If different points `p i` are at least `δ` apart,
then `∑_i e^{-γ‖p i‖} ≤ 8 e^{γδ/2}/(γδ)²` (packing with the discs of radius `δ/2`). -/
theorem discrete_sum_finset {ι : Type*} (p : ι → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖p i - p j‖) {γ : ℝ} (hγ : 0 < γ) (s : Finset ι) :
    ∑ i ∈ s, Real.exp (-(γ * ‖p i‖)) ≤ 8 * Real.exp (γ * δ / 2) / (γ * δ) ^ 2 := by
  have hd : ∀ y ∈ Metric.ball (0 : ℂ) (δ / 2), ‖y‖ ≤ δ / 2 := fun y hy ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le
  have hvol : volume (Metric.ball (0 : ℂ) (δ / 2)) = ENNReal.ofReal (Real.pi * (δ / 2) ^ 2) := by
    rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, mul_comm,
      ENNReal.ofReal_pow (by positivity)]
    simp [NNReal.pi, ENNReal.ofReal, Real.toNNReal_of_nonneg Real.pi_pos.le]
    rfl
  have hdisj : Pairwise (Disjoint on fun i ↦ (fun y ↦ p i + y) '' Metric.ball (0 : ℂ) (δ / 2)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', h⟩
    rw [Metric.mem_ball, dist_zero_right] at hy hy'
    have h1 : p i - p j = y' - y := by
      have : p j + y' = p i + y := h
      linear_combination -this
    have h2 := hsep i j hij
    rw [h1] at h2
    have h3 : ‖y' - y‖ ≤ ‖y'‖ + ‖y‖ := norm_sub_le _ _
    linarith
  have h := lattice_sum_finset p Metric.isOpen_ball.measurableSet hd (by positivity) hvol hdisj
    hγ s
  refine h.trans (le_of_eq ?_)
  rw [show γ * (δ / 2) = γ * δ / 2 by ring]
  field_simp
  ring

/-- **Tail of the sum over a uniformly discrete set.** If different points `p i` are at least
`δ` apart and `r ≥ 0`, then
`∑_{‖p i‖ ≥ r} e^{-γ‖p i‖} ≤ 8 e^{γδ} δ⁻² (1/γ + 1/γ²) (1 + r) e^{-γr}`. -/
theorem discrete_tail_finset {ι : Type*} (p : ι → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖p i - p j‖) {γ r : ℝ} (hγ : 0 < γ) (hr : 0 ≤ r)
    (s : Finset ι) (hs : ∀ i ∈ s, r ≤ ‖p i‖) :
    ∑ i ∈ s, Real.exp (-(γ * ‖p i‖))
      ≤ 8 * Real.exp (γ * δ) / δ ^ 2 * (1 / γ + 1 / γ ^ 2) * ((1 + r) * Real.exp (-(γ * r))) := by
  have hE : Real.exp (γ * δ) = Real.exp (γ * δ / 2) * Real.exp (γ * δ / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rcases le_or_gt (δ / 2) r with hrd | hrd
  · have hd : ∀ y ∈ Metric.ball (0 : ℂ) (δ / 2), ‖y‖ ≤ δ / 2 := fun y hy ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le
    have hvol : volume (Metric.ball (0 : ℂ) (δ / 2)) = ENNReal.ofReal (Real.pi * (δ / 2) ^ 2) := by
      rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, mul_comm,
        ENNReal.ofReal_pow (by positivity)]
      simp [NNReal.pi, ENNReal.ofReal, Real.toNNReal_of_nonneg Real.pi_pos.le]
      rfl
    have hdisj : Pairwise (Disjoint on fun i ↦ (fun y ↦ p i + y) '' Metric.ball (0 : ℂ) (δ / 2)) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', h⟩
      rw [Metric.mem_ball, dist_zero_right] at hy hy'
      have h1 : p i - p j = y' - y := by
        have : p j + y' = p i + y := h
        linear_combination -this
      have h2 := hsep i j hij
      rw [h1] at h2
      have h3 : ‖y' - y‖ ≤ ‖y'‖ + ‖y‖ := norm_sub_le _ _
      linarith
    have h := lattice_tail_finset p Metric.isOpen_ball.measurableSet hd (by positivity) hvol hdisj
      hγ hrd s hs
    refine h.trans ?_
    have hexp : Real.exp (-(γ * (r - δ / 2))) = Real.exp (γ * δ / 2) * Real.exp (-(γ * r)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp, show γ * (δ / 2) = γ * δ / 2 by ring]
    have h4 : (r - δ / 2) / γ + 1 / γ ^ 2 ≤ (1 / γ + 1 / γ ^ 2) * (1 + r) := by
      have h5 : (r - δ / 2) / γ ≤ 1 / γ * r := by
        rw [div_eq_mul_inv, one_div, mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hγ).le
      have h6 : 0 ≤ 1 / γ ^ 2 * r := by positivity
      have h7 : 0 ≤ 1 / γ := by positivity
      nlinarith
    calc 2 * Real.pi * Real.exp (γ * δ / 2) / (Real.pi * (δ / 2) ^ 2)
          * (Real.exp (γ * δ / 2) * Real.exp (-(γ * r))) * ((r - δ / 2) / γ + 1 / γ ^ 2)
        = 8 * Real.exp (γ * δ) / δ ^ 2 * Real.exp (-(γ * r)) * ((r - δ / 2) / γ + 1 / γ ^ 2) := by
          rw [hE]; field_simp; ring
      _ ≤ 8 * Real.exp (γ * δ) / δ ^ 2 * Real.exp (-(γ * r)) * ((1 / γ + 1 / γ ^ 2) * (1 + r)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  · refine (discrete_sum_finset p hδ hsep hγ s).trans ?_
    have h1 : Real.exp (-(γ * δ / 2)) ≤ Real.exp (-(γ * r)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (γ * δ / 2) = Real.exp (γ * δ) * Real.exp (-(γ * δ / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : (1 : ℝ) * Real.exp (-(γ * δ / 2)) ≤ (1 + r) * Real.exp (-(γ * r)) :=
      mul_le_mul (by linarith) h1 (Real.exp_pos _).le (by linarith)
    have h4 : 1 / γ ^ 2 ≤ 1 / γ + 1 / γ ^ 2 := by
      have : 0 ≤ 1 / γ := by positivity
      linarith
    calc 8 * Real.exp (γ * δ / 2) / (γ * δ) ^ 2
        = 8 * Real.exp (γ * δ) / δ ^ 2 * (1 / γ ^ 2) * (1 * Real.exp (-(γ * δ / 2))) := by
          rw [h2]; field_simp
      _ ≤ 8 * Real.exp (γ * δ) / δ ^ 2 * (1 / γ + 1 / γ ^ 2) * ((1 + r) * Real.exp (-(γ * r))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) h3 (by positivity)
            (by positivity)

/-- Summable form of `lattice_tail_finset`. -/
theorem lattice_tail_tsum {ι : Type*} (p : ι → ℂ) {Γ : Set ℂ} (hΓ : MeasurableSet Γ)
    {d area : ℝ} (hd : ∀ y ∈ Γ, ‖y‖ ≤ d) (harea : 0 < area)
    (hvol : volume Γ = ENNReal.ofReal area)
    (hdisj : Pairwise (Disjoint on fun i ↦ (fun y ↦ p i + y) '' Γ))
    {γ r : ℝ} (hγ : 0 < γ) (hr : d ≤ r) :
    Summable (fun i ↦ if r ≤ ‖p i‖ then Real.exp (-(γ * ‖p i‖)) else 0) ∧
      ∑' i, (if r ≤ ‖p i‖ then Real.exp (-(γ * ‖p i‖)) else 0)
        ≤ 2 * Real.pi * Real.exp (γ * d) / area * Real.exp (-(γ * (r - d)))
          * ((r - d) / γ + 1 / γ ^ 2) := by
  classical
  have hfin : ∀ s : Finset ι, ∑ i ∈ s, (if r ≤ ‖p i‖ then Real.exp (-(γ * ‖p i‖)) else 0)
      ≤ 2 * Real.pi * Real.exp (γ * d) / area * Real.exp (-(γ * (r - d)))
        * ((r - d) / γ + 1 / γ ^ 2) := by
    intro s
    rw [← Finset.sum_filter]
    exact lattice_tail_finset p hΓ hd harea hvol hdisj hγ hr _
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)
  have hnn : ∀ i, 0 ≤ (if r ≤ ‖p i‖ then Real.exp (-(γ * ‖p i‖)) else 0) := fun i ↦ by
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hsummable := summable_of_sum_le hnn hfin
  exact ⟨hsummable, hsummable.tsum_le_of_sum_le hfin⟩

/-- **Lemma S2.9.** Let `Λ` be a lattice in the plane and `Γ` a unit cell of `Λ` (a bounded
measurable set of positive area whose `Λ`-translates are pairwise disjoint) that contains the
origin, with area `|Γ|` and diameter `d`. For `γ > 0`, `r ≥ d` and every `ξ`,
`∑_{G ∈ Λ, ‖ξ+G‖ ≥ r} e^{-γ‖ξ+G‖} ≤ 2π e^{γd}/|Γ| · e^{-γ(r-d)} ((r-d)/γ + 1/γ²)`. -/
theorem lattice_tail_sum (Λ : AddSubgroup ℂ) {Γ : Set ℂ} (hΓ : MeasurableSet Γ)
    (h0 : (0 : ℂ) ∈ Γ) (hb : Bornology.IsBounded Γ) (hpos : 0 < volume Γ)
    (hcell : Pairwise (Disjoint on fun G : Λ ↦ (fun y ↦ (G : ℂ) + y) '' Γ))
    {γ r : ℝ} (hγ : 0 < γ) (hr : Metric.diam Γ ≤ r) (ξ : ℂ) :
    Summable (fun G : Λ ↦ if r ≤ ‖ξ + G‖ then Real.exp (-(γ * ‖ξ + G‖)) else 0) ∧
      ∑' G : Λ, (if r ≤ ‖ξ + G‖ then Real.exp (-(γ * ‖ξ + G‖)) else 0)
        ≤ 2 * Real.pi * Real.exp (γ * Metric.diam Γ) / volume.real Γ
          * Real.exp (-(γ * (r - Metric.diam Γ))) * ((r - Metric.diam Γ) / γ + 1 / γ ^ 2) := by
  have hfin : volume Γ ≠ ⊤ := hb.measure_lt_top.ne
  have hd : ∀ y ∈ Γ, ‖y‖ ≤ Metric.diam Γ := fun y hy ↦ by
    have := Metric.dist_le_diam_of_mem hb hy h0
    rwa [dist_zero_right] at this
  have harea : 0 < volume.real Γ := ENNReal.toReal_pos hpos.ne' hfin
  have hvol : volume Γ = ENNReal.ofReal (volume.real Γ) := (ENNReal.ofReal_toReal hfin).symm
  have hdisj : Pairwise (Disjoint on fun G : Λ ↦ (fun y ↦ (ξ + G) + y) '' Γ) := by
    intro G G' hne
    have h := hcell hne
    have himg : ∀ K : Λ, (fun y ↦ (ξ + K) + y) '' Γ
        = (fun z ↦ ξ + z) '' ((fun y ↦ (K : ℂ) + y) '' Γ) := fun K ↦ by
      rw [image_image]; simp only [add_assoc]
    simp only [Function.onFun, himg]
    exact (disjoint_image_iff (add_right_injective ξ)).mpr h
  exact lattice_tail_tsum (fun G : Λ ↦ ξ + G) hΓ hd harea hvol hdisj hγ hr

end DosProofs
