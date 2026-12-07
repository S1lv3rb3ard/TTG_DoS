import DosProofs.ResolventDecay
import DosProofs.ContourFamily

/-!
# Lemma S2.8 with the distance of `z` to the spectrum

The same estimates as in `DosProofs.ResolventDecay`, with the hypothesis `|Im z| ≥ η` replaced
by the hypothesis of the supplement, `dist(z, σ(T)) ≥ η`, which is what its proof of Lemma 2.5
uses on the contour. The resolvent bound for normal operators is `resolvent_cfc_normal` of
`DosProofs.ContourFamily`.

* `resolvent_entry_decay_dist`, `RModel.resolvent_decay_dist`,
  `RModel.resolvent_decay_manuscript_dist` (**Lemma S2.8 as stated in the supplement, with
  `0 < ε ≤ ε₀ < 1`**).
-/

namespace DosProofs

open Complex Finset

section abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type*}

/-- **Combes–Thomas estimate for matrices of finite range.** -/
theorem resolvent_entry_decay_dist (b : HilbertBasis X ℂ H) {T : H →L[ℂ] H} (hsa : IsSelfAdjoint T)
    {C : ℝ} (hC : 0 ≤ C) (hS : SchurBound (fun x y ↦ inner ℂ (b x) (T (b y))) C) {V : Type*}
    [SeminormedAddCommGroup V] (e : X → V) {ρ : ℝ} (hρ : 0 < ρ)
    (hT : ∀ x y, inner ℂ (b x) (T (b y)) ≠ 0 → ‖e x - e y‖ ≤ ρ) {z : ℂ} {η : ℝ} (hη : 0 < η)
    (hz : ∀ w ∈ spectrum ℂ T, η ≤ ‖z - w‖) (x y : X) :
    ‖inner ℂ (b x) (cfc (fun w : ℂ ↦ (z - w)⁻¹) T (b y))‖
      ≤ 2 / η * Real.exp (-(Real.log (1 + η / (2 * (C + 1))) / ρ * ‖e x - e y‖)) := by
  obtain ⟨hr, hr', hrn⟩ := resolvent_cfc_normal hsa.isStarNormal hη hz
  have hu : 0 < η / (2 * (C + 1)) := by positivity
  have hγ0 : 0 < Real.log (1 + η / (2 * (C + 1))) / ρ :=
    div_pos (Real.log_pos (by linarith)) hρ
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = Real.log (1 + η / (2 * (C + 1))) / ρ := ⟨_, rfl⟩
  rw [← hγ] at hγ0 ⊢
  obtain ⟨Rc, hRc⟩ : ∃ Rc : ℝ, Rc = ‖e x - e y‖ := ⟨_, rfl⟩
  rw [← hRc]
  obtain ⟨d, hd⟩ : ∃ d : X → ℝ, d = fun x' ↦ min ‖e x' - e y‖ Rc := ⟨_, rfl⟩
  have hd0 : ∀ x', 0 ≤ d x' := fun x' ↦ by
    rw [hd]; exact le_min (norm_nonneg _) (hRc ▸ norm_nonneg _)
  have hdR : ∀ x', d x' ≤ Rc := fun x' ↦ by rw [hd]; exact min_le_right _ _
  have hdl : ∀ x' y', |d x' - d y'| ≤ ‖e x' - e y'‖ := by
    intro x' y'
    have h1 := abs_min_sub_min_le_max ‖e x' - e y‖ Rc ‖e y' - e y‖ Rc
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h1
    have h2 := abs_norm_sub_norm_le (e x' - e y) (e y' - e y)
    rw [sub_sub_sub_cancel_right] at h2
    rw [hd]
    exact h1.trans h2
  have hβle : ∀ x', |Real.exp (γ * d x')| ≤ Real.exp (γ * Rc) := fun x' ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hdR x') hγ0.le)
  have hβinv : ∀ x', |(Real.exp (γ * d x'))⁻¹| ≤ 1 := fun x' ↦ by
    rw [abs_of_pos (inv_pos.mpr (Real.exp_pos _))]
    exact inv_le_one_of_one_le₀ (Real.one_le_exp (mul_nonneg hγ0.le (hd0 x')))
  have hB : ∀ x', diagOp b (fun x' ↦ Real.exp (γ * d x')) (b x')
      = (Real.exp (γ * d x') : ℂ) • b x' :=
    fun x' ↦ diagOp_apply b (fun x' ↦ Real.exp (γ * d x')) hβle x'
  have hBinv : ∀ x', diagOp b (fun x' ↦ (Real.exp (γ * d x'))⁻¹) (b x')
      = ((Real.exp (γ * d x'))⁻¹ : ℂ) • b x' := fun x' ↦ by
    rw [diagOp_apply b (fun x' ↦ (Real.exp (γ * d x'))⁻¹) hβinv x']
    push_cast
    rfl
  have hBsa : IsSelfAdjoint (diagOp b fun x' ↦ Real.exp (γ * d x')) :=
    diagOp_isSelfAdjoint b _ (Real.exp_pos _).le hβle
  obtain ⟨hinv, hinv'⟩ := diagOp_mul_inv b (fun x' ↦ Real.exp (γ * d x'))
    (fun _ ↦ (Real.exp_pos _).ne') hB hBinv
  have hD : ‖diagOp b (fun x' ↦ Real.exp (γ * d x')) * T
      * diagOp b (fun x' ↦ (Real.exp (γ * d x'))⁻¹) - T‖ ≤ η / 2 := by
    have hκ : ∀ x' y', inner ℂ (b x') (T (b y')) ≠ 0 →
        |Real.exp (γ * d x') / Real.exp (γ * d y') - 1| ≤ η / (2 * (C + 1)) := by
      intro x' y' hne
      have h1 : Real.exp (γ * d x') / Real.exp (γ * d y') = Real.exp (γ * (d x' - d y')) := by
        rw [← Real.exp_sub, mul_sub]
      have h2 : |γ * (d x' - d y')| ≤ γ * ρ := by
        rw [abs_mul, abs_of_pos hγ0]
        exact mul_le_mul_of_nonneg_left ((hdl x' y').trans (hT x' y' hne)) hγ0.le
      have h3 := abs_exp_sub_one_le h2
      have h4 : Real.exp (γ * ρ) = 1 + η / (2 * (C + 1)) := by
        rw [hγ, div_mul_cancel₀ _ hρ.ne', Real.exp_log (by linarith)]
      rw [h1]; linarith
    refine (norm_conj_diag_sub_le b hC hS (fun x' ↦ Real.exp (γ * d x'))
      hBsa hB hBinv hu.le hκ).trans ?_
    have hC1 : 0 < C + 1 := by linarith
    calc η / (2 * (C + 1)) * C = η / 2 * (C / (C + 1)) := by field_simp
      _ ≤ η / 2 * 1 := by
          gcongr
          exact (div_le_one hC1).mpr (by linarith)
      _ = η / 2 := mul_one _
  have h := combes_thomas_entry_exp b hη γ d hBsa hB hBinv hinv hinv' hr hr' hrn hD x y
  have hdx : d x = Rc := by rw [hd]; simp only; rw [← hRc, min_self]
  have hdy : d y = 0 := by
    rw [hd]; simp only
    rw [sub_self, norm_zero]
    exact min_eq_left (hRc ▸ norm_nonneg _)
  rw [hdx, hdy, sub_zero] at h
  exact h

end abstract

section model

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Lemma S2.8 (decay of the resolvent), explicit form.** -/
theorem RModel.resolvent_decay_dist (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (θ : ι → ℝ)
    (Kt : ℂ) {τc W : ℝ} (hτ : 0 ≤ τc) (hρ : 0 < τc + W + ‖Kt‖)
    (hsupp : ∀ s α t β ξ, τc ≤ ‖ξ‖ → M.inter s α t β ξ = 0) (q : ℂ) {z : ℂ} {η : ℝ}
    (hη : 0 < η)
    (hz : ∀ w ∈ spectrum ℂ (M.HW b θ Kt W q), η ≤ ‖z - w‖) (x y : M.Lab) :
    ‖inner ℂ (b x) (cfc (fun w : ℂ ↦ (z - w)⁻¹) (M.HW b θ Kt W q) (b y))‖
      ≤ 2 / η * Real.exp (-(Real.log (1 + η / (2 * (M.CH + 1))) / (τc + W + ‖Kt‖)
        * ‖x.1.spread θ - y.1.spread θ‖)) :=
  resolvent_entry_decay_dist b (M.isSelfAdjoint_HW b θ Kt W q) M.CH_nonneg (M.HW_schur b θ Kt W q)
    (fun x : M.Lab ↦ x.1.spread θ) hρ
    (fun x y hne ↦ M.HW_spread_sub_le b θ Kt hτ hsupp q x y hne) hη hz x y

/-- **Lemma S2.8 in the form of the supplement.** For `0 < ε ≤ ε₀ < 1` and `dist(z, σ(Ĥ_q^{(τ,W)})) ≥ ε`,
`|[R_z(Ĥ_q^{(τ,W)})]_{xy}| ≤ (2/ε) e^{-γ_ε ‖G^e - Ĝ^e‖₂}` with `γ_ε = C' ε / ln(ε⁻¹)` and
`C' = ln(ε₀⁻¹) / (4 (τc + W + |K̃|) (C_H + 1) √(card ι))`. -/
theorem RModel.resolvent_decay_manuscript_dist (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H)
    (θ : ι → ℝ) (Kt : ℂ) {τc W : ℝ} (hτ : 0 ≤ τc) (hρ : 0 < τc + W + ‖Kt‖)
    (hsupp : ∀ s α t β ξ, τc ≤ ‖ξ‖ → M.inter s α t β ξ = 0) (q : ℂ) {z : ℂ} {ε ε₀ : ℝ}
    (hε : 0 < ε) (hε₀ : ε ≤ ε₀) (hε₀1 : ε₀ < 1) (hz : ∀ w ∈ spectrum ℂ (M.HW b θ Kt W q), ε ≤ ‖z - w‖) (x y : M.Lab) :
    ‖inner ℂ (b x) (cfc (fun w : ℂ ↦ (z - w)⁻¹) (M.HW b θ Kt W q) (b y))‖
      ≤ 2 / ε * Real.exp (-(Real.log ε₀⁻¹
          / (4 * (τc + W + ‖Kt‖) * (M.CH + 1) * √(Fintype.card ι)) * ε / Real.log ε⁻¹
        * √(∑ r, ‖x.1.spread θ r - y.1.spread θ r‖ ^ 2))) := by
  have hC := M.CH_nonneg
  have hC1 : 0 < M.CH + 1 := by linarith
  refine (M.resolvent_decay_dist b θ Kt hτ hρ hsupp q hε hz x y).trans ?_
  have h2ε : 0 ≤ 2 / ε := by positivity
  refine mul_le_mul_of_nonneg_left ?_ h2ε
  rw [Real.exp_le_exp, neg_le_neg_iff]
  -- notation
  have hcard : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨x.1.lay⟩
  have hs : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.mpr hcard
  have hε₀pos : 0 < ε₀ := hε.trans_le hε₀
  have hl₀ : 0 < Real.log ε₀⁻¹ := Real.log_pos ((one_lt_inv₀ hε₀pos).mpr hε₀1)
  have hll : Real.log ε₀⁻¹ ≤ Real.log ε⁻¹ :=
    Real.log_le_log (inv_pos.mpr hε₀pos) ((inv_le_inv₀ hε₀pos hε).mpr hε₀)
  have hl : 0 < Real.log ε⁻¹ := hl₀.trans_le hll
  have hd2 := sqrt_sum_sq_le (x.1.spread θ - y.1.spread θ)
  simp only [Pi.sub_apply] at hd2
  have hdn : 0 ≤ ‖x.1.spread θ - y.1.spread θ‖ := norm_nonneg _
  -- `ln(1 + u) ≥ u / 2` for `u = ε / (2 (C_H + 1)) ≤ 1`
  have hu0 : 0 < ε / (2 * (M.CH + 1)) := by positivity
  have hu1 : ε / (2 * (M.CH + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hlog : ε / (2 * (M.CH + 1)) / 2 ≤ Real.log (1 + ε / (2 * (M.CH + 1))) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + ε / (2 * (M.CH + 1)) by linarith)
    have h2 : ε / (2 * (M.CH + 1)) / 2 ≤ 1 - (1 + ε / (2 * (M.CH + 1)))⁻¹ := by
      have h3 : 1 - (1 + ε / (2 * (M.CH + 1)))⁻¹
          = ε / (2 * (M.CH + 1)) / (1 + ε / (2 * (M.CH + 1))) := by
        field_simp; ring
      rw [h3]
      exact div_le_div_of_nonneg_left hu0.le (by linarith) (by linarith)
    linarith
  have hγ : ε / (4 * (τc + W + ‖Kt‖) * (M.CH + 1))
      ≤ Real.log (1 + ε / (2 * (M.CH + 1))) / (τc + W + ‖Kt‖) := by
    rw [le_div_iff₀ hρ]
    have e : ε / (4 * (τc + W + ‖Kt‖) * (M.CH + 1)) * (τc + W + ‖Kt‖)
        = ε / (2 * (M.CH + 1)) / 2 := by field_simp; ring
    rw [e]; exact hlog
  have hcoef : 0 ≤ Real.log ε₀⁻¹ / (4 * (τc + W + ‖Kt‖) * (M.CH + 1) * √(Fintype.card ι)) * ε
      / Real.log ε⁻¹ := by positivity
  calc Real.log ε₀⁻¹ / (4 * (τc + W + ‖Kt‖) * (M.CH + 1) * √(Fintype.card ι)) * ε
        / Real.log ε⁻¹ * √(∑ r, ‖x.1.spread θ r - y.1.spread θ r‖ ^ 2)
      ≤ Real.log ε₀⁻¹ / (4 * (τc + W + ‖Kt‖) * (M.CH + 1) * √(Fintype.card ι)) * ε
        / Real.log ε⁻¹ * (√(Fintype.card ι) * ‖x.1.spread θ - y.1.spread θ‖) :=
        mul_le_mul_of_nonneg_left hd2 hcoef
    _ = ε / (4 * (τc + W + ‖Kt‖) * (M.CH + 1)) * ‖x.1.spread θ - y.1.spread θ‖
        * (Real.log ε₀⁻¹ / Real.log ε⁻¹) := by field_simp
    _ ≤ ε / (4 * (τc + W + ‖Kt‖) * (M.CH + 1)) * ‖x.1.spread θ - y.1.spread θ‖ * 1 := by
        gcongr
        exact (div_le_one hl).mpr hll
    _ = ε / (4 * (τc + W + ‖Kt‖) * (M.CH + 1)) * ‖x.1.spread θ - y.1.spread θ‖ := mul_one _
    _ ≤ Real.log (1 + ε / (2 * (M.CH + 1))) / (τc + W + ‖Kt‖)
        * ‖x.1.spread θ - y.1.spread θ‖ := mul_le_mul_of_nonneg_right hγ hdn

end model

end DosProofs
