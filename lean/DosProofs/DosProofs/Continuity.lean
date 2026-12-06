import DosProofs.TightBinding
import DosProofs.ModelCovariance
import DosProofs.StrongCont
import DosProofs.Unfolding

/-!
# Continuity in `q` and Proposition 2.3 (ii)

* `RModel.IsUC`: the functions `h̃` and `ĥ` are uniformly continuous (uniformly in the indices).
* `RModel.IsUC.norm_Hhat_sub_le`, `RModel.IsUC.continuous_Hhat`: `q ↦ Ĥ_q` is uniformly
  continuous in the operator norm (Schur test).
* `strong_setProj`: the projections `P_W(q)` are strongly continuous at every `q₀` at which no
  label enters or leaves the window.
* `RModel.continuousAt_diag_cfc_HW`: `q ↦ [f(Ĥ_q^{(·,W)})]_{x,x}` is continuous at every `q₀`
  that lies on none of the circles `‖ζ_y(q)‖ = W`.
* `RModel.moire_ii`: **Proposition 2.3 (ii)**: the function `F(q) = [f(Ĥ_q^{(·,W)})]_{0α,0α}`
  is bounded, continuous at almost every point, and satisfies (2.90).
-/

namespace DosProofs

open ComplexConjugate Complex Finset Filter Topology MeasureTheory

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]

/-- The hopping data with translated arguments. -/
def Hopping.translate (M : Hopping ι A) (d : ℂ) : Hopping ι A where
  τ := M.τ
  c := M.c
  intra := fun s α β p ↦ M.intra s α β (p + d)
  inter := fun s α t β ξ ↦ M.inter s α t β (ξ + d)

theorem Hopping.entry_translate (M : Hopping ι A) (d q : ℂ) (x y : Label ι A) :
    (M.translate d).entry q x y = M.entry (q + d) x y := by
  unfold Hopping.entry Hopping.translate
  simp only
  rw [show q + ∑ t, x.G t + d = q + d + ∑ t, x.G t by ring,
    show q + y.G x.lay + ∑ t, x.G t + d = q + d + y.G x.lay + ∑ t, x.G t by ring]

/-- Uniform continuity of the intralayer and interlayer functions, uniformly in the indices. -/
structure RModel.IsUC (M : RModel ι A) : Prop where
  intra : ∀ ε > 0, ∃ η > 0, ∀ d : ℂ, ‖d‖ < η →
    ∀ s α β p, ‖M.intra s α β p - M.intra s α β (p + d)‖ ≤ ε
  inter : ∀ ε > 0, ∃ η > 0, ∀ d : ℂ, ‖d‖ < η →
    ∀ s α t β ξ, ‖M.c s * M.c t * (M.inter s α t β ξ - M.inter s α t β (ξ + d))‖ ≤ ε

section Hilbert

variable [Fintype A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The Schur bound of `Ĥ_q - Ĥ_{q+d}` for `‖d‖ ≤ 1`. -/
theorem RModel.norm_Hhat_sub_translate_le (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H)
    (q d : ℂ) (hd : ‖d‖ ≤ 1) {ε₁ ω : ℝ} (hε₁ : 0 ≤ ε₁) (hω : 0 ≤ ω)
    (h1 : ∀ s α β p, ‖M.intra s α β p - M.intra s α β (p + d)‖ ≤ ε₁)
    (h2 : ∀ s α t β ξ, ‖M.c s * M.c t * (M.inter s α t β ξ - M.inter s α t β (ξ + d))‖ ≤ ω) :
    ‖M.Hhat b q - M.Hhat b (q + d)‖ ≤ Fintype.card A * ε₁ + Fintype.card ι
      * (Fintype.card A * (√(ω * (2 * M.Ce * Real.exp M.γ)) * sumK (M.γ / 2) M.δ)) := by
  have hγ := M.γ_pos
  have hCe := M.Ce_nonneg
  set B : ℝ := 2 * M.Ce * Real.exp M.γ with hB
  have hB0 : 0 ≤ B := by positivity
  set F : ℂ → ℝ := fun ξ ↦ √(ω * B) * Real.exp (-(M.γ / 2 * ‖ξ‖)) with hF
  have hF0 : ∀ ξ, 0 ≤ F ξ := fun ξ ↦ by simp only [hF]; positivity
  have hinter : ∀ s α t β ξ,
      ‖M.c s * M.c t * (M.inter s α t β ξ - M.inter s α t β (ξ + d))‖ ≤ F ξ := by
    intro s α t β ξ
    set x := ‖M.c s * M.c t * (M.inter s α t β ξ - M.inter s α t β (ξ + d))‖ with hx
    have hx0 : 0 ≤ x := norm_nonneg _
    have hxω : x ≤ ω := h2 s α t β ξ
    have hxB : x ≤ B * Real.exp (-(M.γ * ‖ξ‖)) := by
      have e1 : M.c s * M.c t * (M.inter s α t β ξ - M.inter s α t β (ξ + d))
          = M.c s * M.c t * M.inter s α t β ξ - M.c s * M.c t * M.inter s α t β (ξ + d) := by
        ring
      have e2 : ‖ξ‖ - 1 ≤ ‖ξ + d‖ := by
        have := norm_sub_le (ξ + d) d
        rw [add_sub_cancel_right] at this
        linarith
      have e3 : Real.exp (-(M.γ * ‖ξ + d‖)) ≤ Real.exp M.γ * Real.exp (-(M.γ * ‖ξ‖)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have e4 : Real.exp (-(M.γ * ‖ξ‖)) ≤ Real.exp M.γ * Real.exp (-(M.γ * ‖ξ‖)) :=
        le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp hγ.le)
      calc x ≤ ‖M.c s * M.c t * M.inter s α t β ξ‖
              + ‖M.c s * M.c t * M.inter s α t β (ξ + d)‖ := by
            rw [hx, e1]; exact norm_sub_le _ _
        _ ≤ M.Ce * Real.exp (-(M.γ * ‖ξ‖)) + M.Ce * Real.exp (-(M.γ * ‖ξ + d‖)) :=
            add_le_add (M.inter_le _ _ _ _ _) (M.inter_le _ _ _ _ _)
        _ ≤ M.Ce * (Real.exp M.γ * Real.exp (-(M.γ * ‖ξ‖)))
              + M.Ce * (Real.exp M.γ * Real.exp (-(M.γ * ‖ξ‖))) :=
            add_le_add (mul_le_mul_of_nonneg_left e4 hCe) (mul_le_mul_of_nonneg_left e3 hCe)
        _ = B * Real.exp (-(M.γ * ‖ξ‖)) := by rw [hB]; ring
    have hsq : x * x ≤ F ξ * F ξ := by
      have e5 : F ξ * F ξ = ω * (B * Real.exp (-(M.γ * ‖ξ‖))) := by
        simp only [hF]
        have e6 : Real.exp (-(M.γ / 2 * ‖ξ‖)) * Real.exp (-(M.γ / 2 * ‖ξ‖))
            = Real.exp (-(M.γ * ‖ξ‖)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc √(ω * B) * Real.exp (-(M.γ / 2 * ‖ξ‖)) * (√(ω * B) * Real.exp (-(M.γ / 2 * ‖ξ‖)))
            = √(ω * B) * √(ω * B)
              * (Real.exp (-(M.γ / 2 * ‖ξ‖)) * Real.exp (-(M.γ / 2 * ‖ξ‖))) := by ring
          _ = _ := by rw [Real.mul_self_sqrt (mul_nonneg hω hB0), e6]; ring
      rw [e5]
      exact mul_le_mul hxω hxB hx0 hω
    exact nonneg_le_nonneg_of_sq_le_sq (hF0 ξ) hsq
  have hS : ∀ t p, ∀ s : Finset (M.Λ t), ∑ g ∈ s, F (p + (g : ℂ))
      ≤ √(ω * B) * sumK (M.γ / 2) M.δ := by
    intro t p s
    simp only [hF]
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    refine discrete_sum_finset (fun g : M.Λ t ↦ p + (g : ℂ)) M.δ_pos (fun g g' hne ↦ ?_)
      (half_pos hγ) s
    have e : p + (g : ℂ) - (p + (g' : ℂ)) = ((g - g' : M.Λ t) : ℂ) := by push_cast; ring
    rw [e]
    exact M.sep t _ (g - g').2 fun h ↦ hne (sub_eq_zero.mp (Subtype.ext h))
  exact norm_sub_le_of_entries M.toHopping (M.toHopping.translate d) rfl rfl M.Λ F hε₁
    (mul_nonneg (Real.sqrt_nonneg _) (sumK_nonneg _ _)) hF0 h1 hinter hS q b
    (M.Hhat b q) (M.Hhat b (q + d)) (M.Hhat_entry b q)
    (fun x y ↦ by rw [M.Hhat_entry, Hopping.entry_translate])
    (M.entry_herm q)
    (fun x y ↦ by rw [Hopping.entry_translate, Hopping.entry_translate]; exact M.entry_herm _ x y)

omit [CompleteSpace H] in
/-- `q ↦ Ĥ_q` is uniformly continuous in the operator norm. -/
theorem RModel.IsUC.norm_Hhat_sub_le {M : RModel ι A} (hUC : M.IsUC)
    (b : HilbertBasis M.Lab ℂ H) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ q d : ℂ, ‖d‖ < η → ‖M.Hhat b q - M.Hhat b (q + d)‖ ≤ ε := by
  set N : ℝ := (Fintype.card A : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set K : ℝ := (Fintype.card ι : ℝ) * ((Fintype.card A : ℝ) * sumK (M.γ / 2) M.δ) with hK
  have hK0 : 0 ≤ K := by
    have := sumK_nonneg (M.γ / 2) M.δ
    positivity
  set B : ℝ := 2 * M.Ce * Real.exp M.γ with hB
  have hB0 : 0 ≤ B := by have := M.Ce_nonneg; positivity
  set ε₁ : ℝ := ε / (2 * (N + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  set t : ℝ := ε / (2 * (K + 1)) with ht
  have ht0 : 0 < t := by positivity
  set ω : ℝ := t ^ 2 / (B + 1) with hω
  have hω0 : 0 < ω := by positivity
  obtain ⟨η₁, hη₁, h1⟩ := hUC.intra ε₁ hε₁0
  obtain ⟨η₂, hη₂, h2⟩ := hUC.inter ω hω0
  refine ⟨min 1 (min η₁ η₂), by positivity, fun q d hd ↦ ?_⟩
  have hd1 : ‖d‖ ≤ 1 := (hd.trans_le (min_le_left _ _)).le
  have hdη₁ : ‖d‖ < η₁ := hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdη₂ : ‖d‖ < η₂ := hd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine (M.norm_Hhat_sub_translate_le b q d hd1 hε₁0.le hω0.le (h1 d hdη₁) (h2 d hdη₂)).trans ?_
  have hsqrt : √(ω * B) ≤ t := by
    rw [show t = √(t ^ 2) from (Real.sqrt_sq ht0.le).symm]
    refine Real.sqrt_le_sqrt ?_
    rw [hω, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg t]
  have e1 : N * ε₁ ≤ ε / 2 := by
    rw [hε₁, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have e2 : K * t ≤ ε / 2 := by
    rw [ht, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have e3 : (Fintype.card ι : ℝ) * (Fintype.card A * (√(ω * B) * sumK (M.γ / 2) M.δ))
      = K * √(ω * B) := by rw [hK]; ring
  rw [e3]
  nlinarith [mul_le_mul_of_nonneg_left hsqrt hK0]

omit [CompleteSpace H] in
theorem RModel.IsUC.continuous_Hhat {M : RModel ι A} (hUC : M.IsUC)
    (b : HilbertBasis M.Lab ℂ H) : Continuous fun q ↦ M.Hhat b q := by
  rw [Metric.continuous_iff]
  intro q ε hε
  obtain ⟨η, hη, h⟩ := hUC.norm_Hhat_sub_le b (half_pos hε)
  refine ⟨η, hη, fun q' hq' ↦ ?_⟩
  rw [dist_eq_norm] at hq' ⊢
  have := h q (q' - q) hq'
  rw [add_sub_cancel] at this
  rw [← norm_neg, neg_sub]
  linarith

end Hilbert

/-! ### The projections -/

section proj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type*}

theorem norm_le_one_of_proj {P : H →L[ℂ] H} (hsa : IsSelfAdjoint P) (hid : P * P = P) :
    ‖P‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  have h1 : inner ℂ (P v) (P v) = inner ℂ v (P v) := by
    have h2 := ContinuousLinearMap.adjoint_inner_left P (P v) v
    rw [hsa.adjoint_eq] at h2
    rw [h2, ← mul_apply_eq_comp, hid]
  have h3 : ‖P v‖ ^ 2 ≤ ‖v‖ * ‖P v‖ := by
    have h4 : ‖P v‖ ^ 2 = RCLike.re (inner ℂ (P v) (P v)) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [h4, h1]
    exact re_inner_le_norm v (P v)
  by_cases h0 : ‖P v‖ = 0
  · rw [h0]; exact norm_nonneg v
  · have hpos : 0 < ‖P v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

theorem norm_setProj_le (b : HilbertBasis X ℂ H) (U : Set X) : ‖setProj b U‖ ≤ 1 :=
  norm_le_one_of_proj (setProj_isSelfAdjoint b U) (setProj_idem b U)

/-- The projections onto sets of labels `U i` converge strongly to the projection onto `U₀` if
every label is eventually in `U i` exactly when it is in `U₀`. -/
theorem strong_setProj {α : Type*} {l : Filter α} (b : HilbertBasis X ℂ H) (U : α → Set X)
    (U₀ : Set X) (h : ∀ x, ∀ᶠ i in l, (x ∈ U i ↔ x ∈ U₀)) (v : H) :
    Tendsto (fun i ↦ setProj b (U i) v) l (𝓝 (setProj b U₀ v)) := by
  classical
  refine strong_of_basis b (fun i ↦ norm_setProj_le b (U i)) (fun x ↦ ?_) v
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h x] with i hi
  rw [setProj_apply, setProj_apply]
  by_cases hx : x ∈ U₀
  · simp only [eq_true hx, eq_true (hi.mpr hx), ite_true]
  · simp only [eq_false hx, eq_false (fun h' ↦ hx (hi.mp h')), ite_false]

end proj

section moire

variable [Fintype A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [Fintype A] [CompleteSpace H] [DecidableEq ι] in
theorem zeta_eq_sub (θ : ι → ℝ) (q Kt : ℂ) (x : Label ι A) :
    zeta θ q Kt x = q - (rot (θ x.lay) Kt - ∑ t, (x.G t - rot (θ x.lay - θ t) (x.G t))) := by
  unfold zeta; ring

theorem RModel.norm_HW_le (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (θ : ι → ℝ) (Kt : ℂ)
    (W : ℝ) (q : ℂ) : ‖M.HW b θ Kt W q‖ ≤ M.CH := by
  unfold RModel.HW
  have h1 := norm_setProj_le b (M.window θ Kt W q)
  have h2 := M.norm_Hhat_le b q
  have h3 := M.CH_nonneg
  calc ‖setProj b (M.window θ Kt W q) * M.Hhat b q * setProj b (M.window θ Kt W q)‖
      ≤ ‖setProj b (M.window θ Kt W q)‖ * ‖M.Hhat b q‖ * ‖setProj b (M.window θ Kt W q)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * M.CH * 1 := by gcongr
    _ = M.CH := by ring

/-- The window-truncated operators are strongly continuous at every `q₀` that lies on none of
the circles `‖ζ_y(q)‖ = W`. -/
theorem RModel.strong_HW {M : RModel ι A} (hUC : M.IsUC) (b : HilbertBasis M.Lab ℂ H)
    (θ : ι → ℝ) (Kt : ℂ) (W : ℝ) {q₀ : ℂ} (hq₀ : ∀ y : M.Lab, ‖zeta θ q₀ Kt y.1‖ ≠ W) (v : H) :
    Tendsto (fun q ↦ M.HW b θ Kt W q v) (𝓝 q₀) (𝓝 (M.HW b θ Kt W q₀ v)) := by
  have hP : ∀ v, Tendsto (fun q ↦ setProj b (M.window θ Kt W q) v) (𝓝 q₀)
      (𝓝 (setProj b (M.window θ Kt W q₀) v)) := by
    refine strong_setProj b _ _ fun y ↦ ?_
    have hcont : Continuous fun q : ℂ ↦ ‖zeta θ q Kt y.1‖ := by
      unfold zeta; fun_prop
    rcases lt_or_gt_of_ne (hq₀ y) with hlt | hgt
    · filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const hlt] with q hq
      exact ⟨fun _ ↦ hlt, fun _ ↦ hq⟩
    · filter_upwards [continuousAt_const.eventually_lt hcont.continuousAt hgt] with q hq
      exact ⟨fun h ↦ absurd h (not_lt.mpr hq.le), fun h ↦ absurd h (not_lt.mpr hgt.le)⟩
  have hH : ∀ v, Tendsto (fun q ↦ M.Hhat b q v) (𝓝 q₀) (𝓝 (M.Hhat b q₀ v)) := fun v ↦
    ((hUC.continuous_Hhat b).clm_apply continuous_const).tendsto q₀
  have hPH : ∀ v, Tendsto (fun q ↦ (setProj b (M.window θ Kt W q) * M.Hhat b q) v) (𝓝 q₀)
      (𝓝 ((setProj b (M.window θ Kt W q₀) * M.Hhat b q₀) v)) :=
    strong_mul (fun q ↦ norm_setProj_le b _) hP hH
  have hbd : ∀ q, ‖setProj b (M.window θ Kt W q) * M.Hhat b q‖ ≤ M.CH := fun q ↦ by
    calc _ ≤ ‖setProj b (M.window θ Kt W q)‖ * ‖M.Hhat b q‖ := norm_mul_le _ _
      _ ≤ 1 * M.CH := mul_le_mul (norm_setProj_le b _) (M.norm_Hhat_le b q) (norm_nonneg _)
          zero_le_one
      _ = M.CH := one_mul _
  exact strong_mul hbd hPH hP v

/-- `q ↦ [f(Ĥ_q^{(·,W)})]_{x,x}` is continuous at every `q₀` that lies on none of the circles
`‖ζ_y(q)‖ = W`. -/
theorem RModel.continuousAt_diag_cfc_HW {M : RModel ι A} (hUC : M.IsUC)
    (b : HilbertBasis M.Lab ℂ H) (θ : ι → ℝ) (Kt : ℂ) (W : ℝ) (f : ℂ → ℂ)
    (hf : ContinuousOn f ((fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-M.CH) M.CH)) (x : M.Lab) {q₀ : ℂ}
    (hq₀ : ∀ y : M.Lab, ‖zeta θ q₀ Kt y.1‖ ≠ W) :
    ContinuousAt (fun q ↦ inner ℂ (b x) (cfc f (M.HW b θ Kt W q) (b x))) q₀ := by
  have h := strong_cfc (fun q ↦ M.isSelfAdjoint_HW b θ Kt W q) (M.isSelfAdjoint_HW b θ Kt W q₀)
    (fun q ↦ M.norm_HW_le b θ Kt W q) (M.norm_HW_le b θ Kt W q₀)
    (M.strong_HW hUC b θ Kt W hq₀) f hf (b x)
  exact (tendsto_const_nhds (x := b x)).inner h

/-- The exceptional set: the union of the circles `‖ζ_y(q)‖ = W`. -/
def RModel.circles (M : RModel ι A) (θ : ι → ℝ) (Kt : ℂ) (W : ℝ) : Set ℂ :=
  ⋃ y : M.Lab, {q | ‖zeta θ q Kt y.1‖ = W}

omit [Fintype A] [DecidableEq ι] in
theorem RModel.measurableSet_circles (M : RModel ι A) [Countable M.Lab] (θ : ι → ℝ) (Kt : ℂ)
    (W : ℝ) : MeasurableSet (M.circles θ Kt W) := by
  refine MeasurableSet.iUnion fun y ↦ ?_
  have hcont : Continuous fun q : ℂ ↦ ‖zeta θ q Kt y.1‖ := by
    unfold zeta; fun_prop
  exact (isClosed_eq hcont continuous_const).measurableSet

omit [Fintype A] [DecidableEq ι] in
theorem RModel.volume_circles (M : RModel ι A) [Countable M.Lab] (θ : ι → ℝ) (Kt : ℂ)
    (W : ℝ) : volume (M.circles θ Kt W) = 0 := by
  refine measure_iUnion_null fun y ↦ ?_
  have : {q : ℂ | ‖zeta θ q Kt y.1‖ = W}
      = Metric.sphere (rot (θ y.1.lay) Kt
          - ∑ t, (y.1.G t - rot (θ y.1.lay - θ t) (y.1.G t))) W := by
    ext q
    rw [Set.mem_ofPred_eq, zeta_eq_sub, mem_sphere_iff_norm]
  rw [this]
  exact Measure.addHaar_sphere volume _ _

/-- **Proposition 2.3 (ii).** Let `F(q) = [f(Ĥ_q^{(·,W)})]_{0α,0α}`, with `f` continuous on the
segment `[-M.CH, M.CH]` that contains all spectra. Then `F` is bounded, `F` is continuous at
almost every point, and for every lattice `Λm` with fundamental domain `D` whose vectors are of
the form `G = ∑_t Rot(θ_t) w_t` with `∑_t w_t = 0` and `Rot(θ_t) w_t ∈ ℛ_t^*` (the moiré
reciprocal lattice, `w_j = -Bn`, `w_k = Bn`, `w_l = 0`),
`∫_{B_W(K̃_j)} F = ∫_D ∑_{G, ‖q - K̃_j + G‖ < W} [f(Ĥ_q^{(·,W)})]_{Gα,Gα} dq`, equation (2.90). -/
theorem RModel.moire_ii {M : RModel ι A} [Countable M.Lab] (hUC : M.IsUC)
    (b : HilbertBasis M.Lab ℂ H) (θ : ι → ℝ) (Kt : ℂ) (W : ℝ) (f : ℂ → ℂ)
    (hf : ContinuousOn f ((fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-M.CH) M.CH)) (j : ι) (α : A)
    (Λm : AddSubgroup ℂ) [Countable Λm] {D : Set ℂ} (hD : IsAddFundamentalDomain Λm D volume)
    (w : Λm → ι → ℂ) (hw0 : ∀ G, ∑ t, w G t = 0) (hwΛ : ∀ G t, rot (θ t) (w G t) ∈ M.Λ t)
    (hwG : ∀ G : Λm, ∑ t, rot (θ t) (w G t) = (G : ℂ)) :
    (∃ B, ∀ q, ‖inner ℂ (b (M.zeroLab j α))
        (cfc f (M.HW b θ Kt W q) (b (M.zeroLab j α)))‖ ≤ B)
    ∧ (∀ᵐ q₀ : ℂ, ContinuousAt (fun q ↦ inner ℂ (b (M.zeroLab j α))
        (cfc f (M.HW b θ Kt W q) (b (M.zeroLab j α)))) q₀)
    ∧ ∫ q in Metric.ball (rot (θ j) Kt) W,
        inner ℂ (b (M.zeroLab j α)) (cfc f (M.HW b θ Kt W q) (b (M.zeroLab j α)))
      = ∫ q in D, ∑' G : Λm, (if ‖q - rot (θ j) Kt + G‖ < W then
          inner ℂ (b (M.shiftLab _ (hwΛ G) (M.zeroLab j α)))
            (cfc f (M.HW b θ Kt W q) (b (M.shiftLab _ (hwΛ G) (M.zeroLab j α)))) else 0) := by
  set F : ℂ → ℂ := fun q ↦ inner ℂ (b (M.zeroLab j α))
    (cfc f (M.HW b θ Kt W q) (b (M.zeroLab j α))) with hFdef
  -- boundedness
  obtain ⟨B₀, hB₀⟩ := ((isCompact_Icc (a := -M.CH) (b := M.CH)).image
    Complex.continuous_ofReal).exists_bound_of_continuousOn hf
  have hbound : ∀ q, ‖F q‖ ≤ max B₀ 0 := by
    intro q
    have h1 : ‖cfc f (M.HW b θ Kt W q)‖ ≤ max B₀ 0 :=
      norm_cfc_le_of_segment (M.isSelfAdjoint_HW b θ Kt W q) (M.norm_HW_le b θ Kt W q) f
        (le_max_right _ _) fun x hx ↦ (hB₀ _ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    calc ‖F q‖ ≤ ‖b (M.zeroLab j α)‖ * ‖cfc f (M.HW b θ Kt W q) (b (M.zeroLab j α))‖ :=
          norm_inner_le_norm _ _
      _ ≤ 1 * (max B₀ 0 * 1) := by
          rw [b.orthonormal.1]
          refine mul_le_mul_of_nonneg_left ?_ zero_le_one
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          rw [b.orthonormal.1]
          exact mul_le_mul_of_nonneg_right h1 zero_le_one
      _ = max B₀ 0 := by ring
  -- continuity outside the circles
  have hcontAt : ∀ q₀ ∉ M.circles θ Kt W, ContinuousAt F q₀ := by
    intro q₀ hq₀
    refine M.continuousAt_diag_cfc_HW hUC b θ Kt W f hf _ fun y hy ↦ hq₀ ?_
    exact Set.mem_iUnion.mpr ⟨y, hy⟩
  have hnull := M.volume_circles θ Kt W
  have hae : ∀ᵐ q₀ : ℂ, q₀ ∉ M.circles θ Kt W := measure_eq_zero_iff_ae_notMem.mp hnull
  refine ⟨⟨max B₀ 0, hbound⟩, hae.mono hcontAt, ?_⟩
  -- integrability
  have hmeas : AEStronglyMeasurable F volume := by
    have h1 : ContinuousOn F (M.circles θ Kt W)ᶜ := fun q hq ↦
      (hcontAt q hq).continuousWithinAt
    have h2 := h1.aestronglyMeasurable (μ := volume) (M.measurableSet_circles θ Kt W).compl
    have hae' : ∀ᵐ q₀ : ℂ, q₀ ∈ (M.circles θ Kt W)ᶜ := hae
    rwa [Measure.restrict_eq_self_of_ae_mem hae'] at h2
  have hint : IntegrableOn F (Metric.ball (rot (θ j) Kt) W) :=
    Measure.integrableOn_of_bounded (measure_ball_lt_top).ne hmeas
      (Eventually.of_forall hbound)
  rw [integral_ball_eq_integral_cell Λm hD (rot (θ j) Kt) W hint]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ tsum_congr fun G ↦ ?_)
  have hsp : ContinuousOn f (spectrum ℂ (M.HW b θ Kt W q)) :=
    hf.mono (spectrum_subset_segment (M.isSelfAdjoint_HW b θ Kt W q) (M.norm_HW_le b θ Kt W q))
  have h := M.diag_cfc_window_shift b θ Kt W (w G) (hw0 G) (hwΛ G) q f hsp (M.zeroLab j α)
  rw [hwG G] at h
  simp only [hFdef, h]

end moire

/-- **Proposition 2.3 (ii), the cell lies in the disk.** If `u`, `v` and `u + v` have the same
length `ρ` (for the moiré reciprocal lattice `ρ = √3 ‖K_j - K_k‖`), the points `y₁ u + y₂ v` with
`y ∈ [0, 1)²` have length less than `ρ`. -/
theorem norm_cell_lt {u v : ℂ} {ρ : ℝ} (hu : ‖u‖ = ρ) (hv : ‖v‖ = ρ) (huv : ‖u + v‖ = ρ)
    (hρ : 0 < ρ) {y₁ y₂ : ℝ} (h1 : 0 ≤ y₁) (h1' : y₁ < 1) (h2 : 0 ≤ y₂) (h2' : y₂ < 1) :
    ‖(y₁ : ℂ) * u + (y₂ : ℂ) * v‖ < ρ := by
  have hu2 : u.re ^ 2 + u.im ^ 2 = ρ ^ 2 := by
    rw [← hu, Complex.sq_norm, Complex.normSq_apply]; ring
  have hv2 : v.re ^ 2 + v.im ^ 2 = ρ ^ 2 := by
    rw [← hv, Complex.sq_norm, Complex.normSq_apply]; ring
  have huv2 : (u.re + v.re) ^ 2 + (u.im + v.im) ^ 2 = ρ ^ 2 := by
    rw [← huv, Complex.sq_norm, Complex.normSq_apply]; simp only [add_re, add_im]; ring
  have hdot : u.re * v.re + u.im * v.im = -(ρ ^ 2) / 2 := by nlinarith
  have hsq : ‖(y₁ : ℂ) * u + (y₂ : ℂ) * v‖ ^ 2 = ρ ^ 2 * (y₁ ^ 2 - y₁ * y₂ + y₂ ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero,
      add_zero]
    have e : (y₁ * u.re + y₂ * v.re) * (y₁ * u.re + y₂ * v.re)
        + (y₁ * u.im + y₂ * v.im) * (y₁ * u.im + y₂ * v.im)
        = y₁ ^ 2 * (u.re ^ 2 + u.im ^ 2) + y₂ ^ 2 * (v.re ^ 2 + v.im ^ 2)
          + 2 * y₁ * y₂ * (u.re * v.re + u.im * v.im) := by ring
    rw [e, hu2, hv2, hdot]; ring
  have hy : y₁ ^ 2 - y₁ * y₂ + y₂ ^ 2 < 1 := by
    rcases le_total y₁ y₂ with h | h
    · nlinarith
    · nlinarith
  have hlt : ‖(y₁ : ℂ) * u + (y₂ : ℂ) * v‖ ^ 2 < ρ ^ 2 := by
    rw [hsq]; nlinarith [pow_pos hρ 2]
  exact lt_of_pow_lt_pow_left₀ 2 hρ.le hlt

/-! ### Uniform continuity for the tight-binding data -/

theorem dot_eq_re (a b : ℂ) : dot a b = (conj a * b).re := by
  simp [dot, mul_re]

theorem abs_dot_le (a b : ℂ) : |dot a b| ≤ ‖a‖ * ‖b‖ := by
  rw [dot_eq_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, RCLike.norm_conj]

/-- `x e^{-γx} ≤ (2/γ) e^{-γx/2}` for `x ≥ 0`. -/
theorem mul_exp_neg_le {γ x : ℝ} (hγ : 0 < γ) :
    x * Real.exp (-(γ * x)) ≤ 2 / γ * Real.exp (-(γ / 2 * x)) := by
  have h1 : Real.exp (-(γ * x)) = Real.exp (-(γ / 2 * x)) * Real.exp (-(γ / 2 * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : γ / 2 * x * Real.exp (-(γ / 2 * x)) ≤ 1 := by
    have h3 := Real.add_one_le_exp (γ / 2 * x)
    have h4 : Real.exp (-(γ / 2 * x)) * Real.exp (γ / 2 * x) = 1 := by
      rw [← Real.exp_add]; simp
    have h5 := Real.exp_pos (-(γ / 2 * x))
    nlinarith
  have h6 : x * Real.exp (-(γ / 2 * x)) ≤ 2 / γ := by
    rw [le_div_iff₀ hγ]
    linarith
  rw [h1, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le

namespace TBData

variable {ι A : Type*} [Fintype ι] [Fintype A]

/-- A bound of the differences of the orbital shifts. -/
noncomputable def τdiam (D : TBData ι A) : ℝ := ∑ t, ∑ α, ∑ β, ‖D.τ t α - D.τ t β‖

theorem τdiam_le (D : TBData ι A) (t : ι) (α β : A) : ‖D.τ t α - D.τ t β‖ ≤ D.τdiam := by
  unfold τdiam
  refine le_trans ?_ (Finset.single_le_sum (f := fun t ↦ ∑ α, ∑ β, ‖D.τ t α - D.τ t β‖)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (Finset.mem_univ t))
  refine le_trans ?_ (Finset.single_le_sum (f := fun α ↦ ∑ β, ‖D.τ t α - D.τ t β‖)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ α))
  exact Finset.single_le_sum (f := fun β ↦ ‖D.τ t α - D.τ t β‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_univ β)

/-- The Lipschitz constant of the lattice Fourier series `h̃`. -/
noncomputable def Lin (D : TBData ι A) : ℝ :=
  D.Cin * (2 / D.γ₁ + D.τdiam) * ∑ t, sumK (D.γ₁ / 2) (sepConst (D.a₁ t) (D.a₂ t))

theorem τdiam_nonneg (D : TBData ι A) : 0 ≤ D.τdiam :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    norm_nonneg _

theorem Lin_nonneg (D : TBData ι A) : 0 ≤ D.Lin := by
  unfold Lin
  have h1 := D.τdiam_nonneg
  have h2 := D.Cin_nonneg
  have h3 := D.γ₁_pos
  have h4 : 0 ≤ ∑ t, sumK (D.γ₁ / 2) (sepConst (D.a₁ t) (D.a₂ t)) :=
    Finset.sum_nonneg fun _ _ ↦ sumK_nonneg _ _
  positivity

/-- The lattice Fourier series `h̃` is Lipschitz, uniformly in the indices. -/
theorem norm_intra_sub_le (D : TBData ι A) (t : ι) (α β : A) (p d : ℂ) :
    ‖D.intra t α β p - D.intra t α β (p + d)‖ ≤ D.Lin * ‖d‖ := by
  have hs1 := D.intra_summable t α β p
  have hs2 := D.intra_summable t α β (p + d)
  unfold intra
  rw [← hs1.tsum_sub hs2]
  set x : ℤ × ℤ → ℂ := fun n ↦ pt (D.a₁ t) (D.a₂ t) n + (D.τ t α - D.τ t β) with hx
  have hcongr : ∀ n : ℤ × ℤ,
      exp (-(I * dot p (x n))) * D.hin t α β n - exp (-(I * dot (p + d) (x n))) * D.hin t α β n
      = exp (-(I * dot p (x n))) * ((1 - exp (I * (-dot d (x n) : ℝ))) * D.hin t α β n) := by
    intro n
    have h1 : exp (-(I * dot (p + d) (x n)))
        = exp (-(I * dot p (x n))) * exp (I * (-dot d (x n) : ℝ)) := by
      rw [← exp_add, dot_add_left]; congr 1; push_cast; ring
    rw [h1]; ring
  rw [tsum_congr hcongr]
  have hγ := D.γ₁_pos
  have hCin := D.Cin_nonneg
  have hτ := D.τdiam_nonneg
  have hbound : ∀ n : ℤ × ℤ, ‖(1 - exp (I * (-dot d (x n) : ℝ))) * D.hin t α β n‖
      ≤ D.Cin * (2 / D.γ₁ + D.τdiam) * ‖d‖
        * Real.exp (-(D.γ₁ / 2 * ‖pt (D.a₁ t) (D.a₂ t) n‖)) := by
    intro n
    set R := ‖pt (D.a₁ t) (D.a₂ t) n‖ with hR
    have hR0 : 0 ≤ R := norm_nonneg _
    have h1 : ‖1 - exp (I * (-dot d (x n) : ℝ))‖ ≤ ‖d‖ * (R + D.τdiam) := by
      rw [norm_sub_rev]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs, abs_neg]
      refine (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (norm_add_le _ _).trans (add_le_add le_rfl (D.τdiam_le t α β))
    have h2 := D.hin_le t α β n
    have h3 : R * Real.exp (-(D.γ₁ * R)) ≤ 2 / D.γ₁ * Real.exp (-(D.γ₁ / 2 * R)) :=
      mul_exp_neg_le hγ
    have h4 : Real.exp (-(D.γ₁ * R)) ≤ Real.exp (-(D.γ₁ / 2 * R)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [norm_mul]
    calc ‖1 - exp (I * (-dot d (x n) : ℝ))‖ * ‖D.hin t α β n‖
        ≤ ‖d‖ * (R + D.τdiam) * (D.Cin * Real.exp (-(D.γ₁ * R))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = D.Cin * ‖d‖ * (R * Real.exp (-(D.γ₁ * R)) + D.τdiam * Real.exp (-(D.γ₁ * R))) := by
          ring
      _ ≤ D.Cin * ‖d‖ * (2 / D.γ₁ * Real.exp (-(D.γ₁ / 2 * R))
            + D.τdiam * Real.exp (-(D.γ₁ / 2 * R))) :=
          mul_le_mul_of_nonneg_left (add_le_add h3 (mul_le_mul_of_nonneg_left h4 hτ))
            (by positivity)
      _ = _ := by ring
  have hsum : ∀ s : Finset (ℤ × ℤ), ∑ n ∈ s, Real.exp (-(D.γ₁ / 2 * ‖pt (D.a₁ t) (D.a₂ t) n‖))
      ≤ sumK (D.γ₁ / 2) (sepConst (D.a₁ t) (D.a₂ t)) := fun s ↦
    discrete_sum_finset _ (sepConst_pos (D.hA t)) (fun _ _ h ↦ sepConst_le_norm_sub (D.hA t) h)
      (half_pos hγ) s
  refine (norm_tsum_phase_le _ _ _ (fun _ ↦ norm_exp_neg_I_mul _) (by positivity)
    (fun _ ↦ (Real.exp_pos _).le) hsum hbound).2.trans ?_
  have h5 : sumK (D.γ₁ / 2) (sepConst (D.a₁ t) (D.a₂ t))
      ≤ ∑ t, sumK (D.γ₁ / 2) (sepConst (D.a₁ t) (D.a₂ t)) :=
    Finset.single_le_sum (f := fun t ↦ sumK (D.γ₁ / 2) (sepConst (D.a₁ t) (D.a₂ t)))
      (fun _ _ ↦ sumK_nonneg _ _) (Finset.mem_univ t)
  unfold Lin
  calc D.Cin * (2 / D.γ₁ + D.τdiam) * ‖d‖ * sumK (D.γ₁ / 2) (sepConst (D.a₁ t) (D.a₂ t))
      ≤ D.Cin * (2 / D.γ₁ + D.τdiam) * ‖d‖
        * ∑ t, sumK (D.γ₁ / 2) (sepConst (D.a₁ t) (D.a₂ t)) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

omit [Fintype ι] [Fintype A] in
theorem tendsto_hhat_cocompact (D : TBData ι A) (s : ι) (α : A) (t : ι) (β : A) :
    Tendsto (D.hhat s α t β) (cocompact ℂ) (𝓝 0) := by
  refine squeeze_zero_norm (a := fun ξ ↦ D.Cout * Real.exp (-(D.γ₂ * ‖ξ‖)))
    (D.hhat_le s α t β) ?_
  have h1 : Tendsto (fun ξ : ℂ ↦ D.γ₂ * ‖ξ‖) (cocompact ℂ) atTop :=
    (tendsto_norm_cocompact_atTop).const_mul_atTop D.γ₂_pos
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul D.Cout
  simpa using h2

/-- **The functions `h̃` and `ĥ` of the tight-binding data are uniformly continuous**, if the
transforms `ĥ` are continuous. -/
theorem isUC (D : TBData ι A) [DecidableEq ι]
    (hcont : ∀ s α t β, Continuous (D.hhat s α t β)) : D.toRModel.IsUC := by
  constructor
  · intro ε hε
    refine ⟨ε / (D.Lin + 1), div_pos hε (by linarith [D.Lin_nonneg]), fun d hd s α β p ↦ ?_⟩
    refine (D.norm_intra_sub_le s α β p d).trans ?_
    have h1 := D.Lin_nonneg
    rw [lt_div_iff₀ (by linarith)] at hd
    nlinarith [norm_nonneg d]
  · intro ε hε
    have huc : UniformContinuous fun (ξ : ℂ) (i : ι × A × ι × A) ↦
        D.hhat i.1 i.2.1 i.2.2.1 i.2.2.2 ξ :=
      uniformContinuous_pi.mpr fun i ↦
        (hcont i.1 i.2.1 i.2.2.1 i.2.2.2).uniformContinuous_of_tendsto_cocompact
          (D.tendsto_hhat_cocompact _ _ _ _)
    rw [Metric.uniformContinuous_iff] at huc
    have hcs := D.cs_nonneg
    obtain ⟨η, hη, h⟩ := huc (ε / (D.cs ^ 2 + 1)) (by positivity)
    refine ⟨η, hη, fun d hd s α t β ξ ↦ ?_⟩
    have h1 : dist ξ (ξ + d) < η := by rw [dist_eq_norm]; simpa using hd
    have h2 := (dist_le_pi_dist _ _ (s, α, t, β)).trans_lt (h h1)
    rw [dist_eq_norm] at h2
    refine (D.norm_c_mul_le s t _).trans ?_
    have h3 : D.cs ^ 2 * ‖D.hhat s α t β ξ - D.hhat s α t β (ξ + d)‖
        ≤ D.cs ^ 2 * (ε / (D.cs ^ 2 + 1)) :=
      mul_le_mul_of_nonneg_left h2.le (pow_two_nonneg _)
    refine h3.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [pow_two_nonneg D.cs]

instance countable_lab (D : TBData ι A) : Countable D.toRModel.Lab := by
  have : ∀ t, Countable (D.toRModel.Λ t) := fun t ↦
    (Set.countable_range (ptHom (D.b₁ t) (D.b₂ t))).to_subtype
  refine Function.Injective.countable
    (f := fun x : D.toRModel.Lab ↦
      (x.1.lay, x.1.orb, fun t ↦ (⟨x.1.G t, x.2.1 t⟩ : D.toRModel.Λ t))) ?_
  intro x y h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine Subtype.ext (Label.ext' h1 (funext fun t ↦ ?_) h2)
  exact congrArg Subtype.val (congrFun h3 t)

end TBData

end DosProofs
