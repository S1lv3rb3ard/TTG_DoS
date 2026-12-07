import DosProofs.LError
import DosProofs.CombesThomas

/-!
# Decay of the resolvent of `Ĥ_q^{(τ,W)}` (Lemma S2.8)

The Combes–Thomas estimate, with the weight operator constructed and all hypotheses of
`DosProofs.combes_thomas_entry_exp` proved.

* `resolvent_cfc`: for self-adjoint `T` and `|Im z| ≥ η > 0`, the operator
  `R_z = cfc (w ↦ (z - w)⁻¹) T` is the two-sided inverse of `z - T` and `‖R_z‖ ≤ 1/η`.
* `diagOp`: bounded diagonal operators in a Hilbert basis.
* `norm_conj_diag_sub_le`: `‖B T B⁻¹ - T‖ ≤ κ C` by the Schur test, if the absolute row and
  column sums of `T` are at most `C` and `|β_x/β_y - 1| ≤ κ` on the nonzero entries.
* `resolvent_entry_decay`: if the matrix of `T` has range `ρ` with respect to a map `e` of the
  labels into a normed group, then
  `|[R_z]_{xy}| ≤ (2/η) e^{-γ ‖e x - e y‖}` with `γ = ln(1 + η / (2 (C + 1))) / ρ`.
* `RModel.resolvent_decay`: this for `Ĥ_q^{(τ,W)}`, with `e x` the vector `spread x` of
  `DosProofs.LError` (the extension `G^e` of the supplement, rotated back layer by layer) and
  `ρ = τ + W + |K̃|`.
* `RModel.resolvent_decay_manuscript`: the form of Lemma S2.8. For `0 < ε ≤ ε₀ < 1` and
  `|Im z| ≥ ε`, `|[R_z]_{xy}| ≤ (2/ε) e^{-γ_ε ‖G^e - Ĝ^e‖₂}` with
  `γ_ε = C' ε / ln(ε⁻¹)`, `C' = ln(ε₀⁻¹) / (4 ρ (C_H + 1) √3)` (`3` = number of layers).
-/

namespace DosProofs

open Complex Finset

section abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type*}

theorem abs_exp_sub_one_le {t a : ℝ} (h : |t| ≤ a) : |Real.exp t - 1| ≤ Real.exp a - 1 := by
  have h1 : Real.exp |t| ≤ Real.exp a := Real.exp_le_exp.mpr h
  have h2 : |Real.exp t - 1| ≤ Real.exp |t| - 1 := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, abs_of_nonneg (by linarith [Real.one_le_exp ht])]
    · rw [abs_of_nonpos ht, abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr ht])]
      have h3 : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h4 : (Real.exp t - 1) ^ 2 * Real.exp (-t) = Real.exp t + Real.exp (-t) - 2 := by
        have e : (Real.exp t - 1) ^ 2 * Real.exp (-t)
            = Real.exp t * (Real.exp t * Real.exp (-t)) - 2 * (Real.exp t * Real.exp (-t))
              + Real.exp (-t) := by ring
        rw [e, h3]; ring
      have h5 : 0 ≤ (Real.exp t - 1) ^ 2 * Real.exp (-t) :=
        mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      linarith
  linarith

/-- The resolvent of a self-adjoint operator off the real axis. -/
theorem resolvent_cfc {T : H →L[ℂ] H} (hsa : IsSelfAdjoint T) {z : ℂ} {η : ℝ} (hη : 0 < η)
    (hz : η ≤ |z.im|) :
    cfc (fun w : ℂ ↦ (z - w)⁻¹) T * (algebraMap ℂ (H →L[ℂ] H) z - T) = 1
      ∧ (algebraMap ℂ (H →L[ℂ] H) z - T) * cfc (fun w : ℂ ↦ (z - w)⁻¹) T = 1
      ∧ ‖cfc (fun w : ℂ ↦ (z - w)⁻¹) T‖ ≤ 1 / η := by
  have hn : IsStarNormal T := hsa.isStarNormal
  have him : ∀ w ∈ spectrum ℂ T, w.im = 0 := by
    intro w hw
    have hw' : w = (w.re : ℂ) := hsa.mem_spectrum_eq_re hw
    rw [hw', Complex.ofReal_im]
  have hne : ∀ w ∈ spectrum ℂ T, z - w ≠ 0 := by
    intro w hw h0
    have h1 : z = w := sub_eq_zero.mp h0
    rw [h1, him w hw, abs_zero] at hz
    linarith
  have hf : ContinuousOn (fun w : ℂ ↦ (z - w)⁻¹) (spectrum ℂ T) :=
    (continuousOn_const.sub continuousOn_id).inv₀ hne
  have hg : ContinuousOn (fun w : ℂ ↦ z - w) (spectrum ℂ T) :=
    continuousOn_const.sub continuousOn_id
  have hzT : algebraMap ℂ (H →L[ℂ] H) z - T = cfc (fun w : ℂ ↦ z - w) T := by
    rw [cfc_sub (fun _ ↦ z) (fun w ↦ w) T, cfc_const z T, cfc_id' ℂ T]
  have hone : cfc (fun w : ℂ ↦ (z - w)⁻¹ * (z - w)) T = 1 := by
    rw [← cfc_const_one ℂ T]
    exact cfc_congr fun w hw ↦ inv_mul_cancel₀ (hne w hw)
  have hone' : cfc (fun w : ℂ ↦ (z - w) * (z - w)⁻¹) T = 1 := by
    rw [← cfc_const_one ℂ T]
    exact cfc_congr fun w hw ↦ mul_inv_cancel₀ (hne w hw)
  refine ⟨?_, ?_, ?_⟩
  · rw [hzT, ← cfc_mul (fun w ↦ (z - w)⁻¹) (fun w ↦ z - w) T hf hg]; exact hone
  · rw [hzT, ← cfc_mul (fun w ↦ z - w) (fun w ↦ (z - w)⁻¹) T hg hf]; exact hone'
  · refine norm_cfc_le (by positivity) fun w hw ↦ ?_
    rw [norm_inv, one_div]
    have h1 := Complex.abs_im_le_norm (z - w)
    rw [Complex.sub_im, him w hw, sub_zero] at h1
    exact inv_anti₀ hη (hz.trans h1)

open Classical in
/-- The diagonal operator with the entries `β x`. -/
noncomputable def diagOp (b : HilbertBasis X ℂ H) (β : X → ℝ) : H →L[ℂ] H :=
  opOfEntries b fun x y ↦ if x = y then (β x : ℂ) else 0

open Classical in
theorem diagOp_schur (β : X → ℝ) {Bd : ℝ} (hβ : ∀ x, |β x| ≤ Bd) :
    SchurBound (fun x y : X ↦ if x = y then (β x : ℂ) else 0) Bd := by
  constructor
  · intro x s
    have h0 : 0 ≤ Bd := (abs_nonneg _).trans (hβ x)
    simp only [apply_ite norm, norm_zero, Complex.norm_real, Real.norm_eq_abs, Finset.sum_ite_eq]
    split_ifs
    · exact hβ x
    · exact h0
  · intro y s
    have h0 : 0 ≤ Bd := (abs_nonneg _).trans (hβ y)
    simp only [apply_ite norm, norm_zero, Complex.norm_real, Real.norm_eq_abs,
      Finset.sum_ite_eq']
    split_ifs
    · exact hβ y
    · exact h0

omit [CompleteSpace H] in
open Classical in
theorem diagOp_entry (b : HilbertBasis X ℂ H) (β : X → ℝ) {Bd : ℝ} (hβ : ∀ x, |β x| ≤ Bd)
    (x y : X) : inner ℂ (b x) (diagOp b β (b y)) = if x = y then (β x : ℂ) else 0 :=
  opOfEntries_entry b ((abs_nonneg _).trans (hβ x)) (diagOp_schur β hβ) x y

omit [CompleteSpace H] in
theorem diagOp_apply (b : HilbertBasis X ℂ H) (β : X → ℝ) {Bd : ℝ} (hβ : ∀ x, |β x| ≤ Bd)
    (y : X) : diagOp b β (b y) = (β y : ℂ) • b y := by
  classical
  refine vec_ext b fun x ↦ ?_
  rw [diagOp_entry b β hβ, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal x y]
  by_cases h : x = y
  · simp only [eq_true h, ite_true, mul_one]
    rw [h]
  · simp only [eq_false h, ite_false, mul_zero]

theorem diagOp_isSelfAdjoint (b : HilbertBasis X ℂ H) (β : X → ℝ) {Bd : ℝ} (hBd : 0 ≤ Bd)
    (hβ : ∀ x, |β x| ≤ Bd) : IsSelfAdjoint (diagOp b β) := by
  classical
  refine isSelfAdjoint_opOfEntries b hBd (diagOp_schur β hβ) fun x y ↦ ?_
  by_cases h : x = y
  · subst h; simp
  · have h' : ¬ y = x := fun e ↦ h e.symm
    simp [h, h']

omit [CompleteSpace H] in
/-- Two diagonal operators with reciprocal entries are inverse to each other. -/
theorem diagOp_mul_inv (b : HilbertBasis X ℂ H) {B Binv : H →L[ℂ] H} (β : X → ℝ)
    (hβ : ∀ x, β x ≠ 0) (hB : ∀ x, B (b x) = (β x : ℂ) • b x)
    (hBinv : ∀ x, Binv (b x) = ((β x)⁻¹ : ℂ) • b x) : Binv * B = 1 ∧ B * Binv = 1 := by
  have hc : ∀ x, (β x : ℂ) ≠ 0 := fun x ↦ Complex.ofReal_ne_zero.mpr (hβ x)
  constructor
  · refine ext_of_entries b fun x y ↦ ?_
    have : (Binv * B) (b y) = b y := by
      show Binv (B (b y)) = b y
      rw [hB, map_smul, hBinv, smul_smul, mul_inv_cancel₀ (hc y), one_smul]
    rw [this]; rfl
  · refine ext_of_entries b fun x y ↦ ?_
    have : (B * Binv) (b y) = b y := by
      show B (Binv (b y)) = b y
      rw [hBinv, map_smul, hB, smul_smul, inv_mul_cancel₀ (hc y), one_smul]
    rw [this]; rfl

/-- **Schur bound of the commutator with a diagonal weight.** -/
theorem norm_conj_diag_sub_le (b : HilbertBasis X ℂ H) {T : H →L[ℂ] H} {C : ℝ} (hC : 0 ≤ C)
    (hS : SchurBound (fun x y ↦ inner ℂ (b x) (T (b y))) C) {B Binv : H →L[ℂ] H} (β : X → ℝ)
    (hBsa : IsSelfAdjoint B) (hB : ∀ x, B (b x) = (β x : ℂ) • b x)
    (hBinv : ∀ x, Binv (b x) = ((β x)⁻¹ : ℂ) • b x) {κ : ℝ} (hκ : 0 ≤ κ)
    (hκβ : ∀ x y, inner ℂ (b x) (T (b y)) ≠ 0 → |β x / β y - 1| ≤ κ) :
    ‖B * T * Binv - T‖ ≤ κ * C := by
  have hadj : ∀ u v : H, inner ℂ u (B v) = inner ℂ (B u) v := fun u v ↦ by
    have := ContinuousLinearMap.adjoint_inner_right B u v
    rwa [ContinuousLinearMap.isSelfAdjoint_iff'.mp hBsa] at this
  have hent : ∀ x y, inner ℂ (b x) ((B * T * Binv - T) (b y))
      = ((β x / β y - 1 : ℝ) : ℂ) * inner ℂ (b x) (T (b y)) := by
    intro x y
    have e1 : (B * T * Binv - T) (b y) = B (T (Binv (b y))) - T (b y) := rfl
    rw [e1, inner_sub_right, hadj, hBinv, hB, map_smul, inner_smul_right, inner_smul_left,
      Complex.conj_ofReal]
    push_cast
    ring
  have hle : ∀ x y, ‖((β x / β y - 1 : ℝ) : ℂ) * inner ℂ (b x) (T (b y))‖
      ≤ κ * ‖inner ℂ (b x) (T (b y))‖ := by
    intro x y
    by_cases h0 : inner ℂ (b x) (T (b y)) = 0
    · rw [h0, mul_zero, norm_zero, mul_zero]
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hκβ x y h0) (norm_nonneg _)
  have hSa : SchurBound
      (fun x y ↦ ((β x / β y - 1 : ℝ) : ℂ) * inner ℂ (b x) (T (b y))) (κ * C) := by
    constructor
    · intro x s
      calc ∑ y ∈ s, ‖((β x / β y - 1 : ℝ) : ℂ) * inner ℂ (b x) (T (b y))‖
          ≤ ∑ y ∈ s, κ * ‖inner ℂ (b x) (T (b y))‖ := sum_le_sum fun y _ ↦ hle x y
        _ = κ * ∑ y ∈ s, ‖inner ℂ (b x) (T (b y))‖ := by rw [mul_sum]
        _ ≤ κ * C := mul_le_mul_of_nonneg_left (hS.1 x s) hκ
    · intro y s
      calc ∑ x ∈ s, ‖((β x / β y - 1 : ℝ) : ℂ) * inner ℂ (b x) (T (b y))‖
          ≤ ∑ x ∈ s, κ * ‖inner ℂ (b x) (T (b y))‖ := sum_le_sum fun x _ ↦ hle x y
        _ = κ * ∑ x ∈ s, ‖inner ℂ (b x) (T (b y))‖ := by rw [mul_sum]
        _ ≤ κ * C := mul_le_mul_of_nonneg_left (hS.2 y s) hκ
  rw [eq_opOfEntries b hent]
  exact norm_opOfEntries_le b (mul_nonneg hκ hC) hSa

/-- **Combes–Thomas estimate for matrices of finite range.** -/
theorem resolvent_entry_decay (b : HilbertBasis X ℂ H) {T : H →L[ℂ] H} (hsa : IsSelfAdjoint T)
    {C : ℝ} (hC : 0 ≤ C) (hS : SchurBound (fun x y ↦ inner ℂ (b x) (T (b y))) C) {V : Type*}
    [SeminormedAddCommGroup V] (e : X → V) {ρ : ℝ} (hρ : 0 < ρ)
    (hT : ∀ x y, inner ℂ (b x) (T (b y)) ≠ 0 → ‖e x - e y‖ ≤ ρ) {z : ℂ} {η : ℝ} (hη : 0 < η)
    (hz : η ≤ |z.im|) (x y : X) :
    ‖inner ℂ (b x) (cfc (fun w : ℂ ↦ (z - w)⁻¹) T (b y))‖
      ≤ 2 / η * Real.exp (-(Real.log (1 + η / (2 * (C + 1))) / ρ * ‖e x - e y‖)) := by
  obtain ⟨hr, hr', hrn⟩ := resolvent_cfc hsa hη hz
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

/-- The absolute row and column sums of the matrix of `Ĥ_q^{(τ,W)}` are at most `C_H`. -/
theorem RModel.HW_schur (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (θ : ι → ℝ) (Kt : ℂ)
    (W : ℝ) (q : ℂ) :
    SchurBound (fun x y : M.Lab ↦ inner ℂ (b x) (M.HW b θ Kt W q (b y))) M.CH := by
  classical
  have hent : ∀ x y : M.Lab, ‖inner ℂ (b x) (M.HW b θ Kt W q (b y))‖ ≤ ‖M.entry q x.1 y.1‖ := by
    intro x y
    unfold RModel.HW
    rw [inner_proj_mul_mul b (setProj_isSelfAdjoint b _) (fun z ↦ z ∈ M.window θ Kt W q)
      (fun z ↦ setProj_apply b _ z), M.Hhat_entry]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have h := M.schurBound q
  exact ⟨fun x s ↦ (sum_le_sum fun y _ ↦ hent x y).trans (h.1 x s),
    fun y s ↦ (sum_le_sum fun x _ ↦ hent x y).trans (h.2 y s)⟩

/-- A nonzero entry of `Ĥ_q^{(τ,W)}` forces `‖spread x - spread y‖ ≤ τc + W + |K̃|`. -/
theorem RModel.HW_spread_sub_le (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (θ : ι → ℝ)
    (Kt : ℂ) {τc W : ℝ} (hτ : 0 ≤ τc)
    (hsupp : ∀ s α t β ξ, τc ≤ ‖ξ‖ → M.inter s α t β ξ = 0) (q : ℂ) (x y : M.Lab)
    (hne : inner ℂ (b x) (M.HW b θ Kt W q (b y)) ≠ 0) :
    ‖x.1.spread θ - y.1.spread θ‖ ≤ τc + W + ‖Kt‖ := by
  classical
  unfold RModel.HW at hne
  rw [inner_proj_mul_mul b (setProj_isSelfAdjoint b _) (fun z ↦ z ∈ M.window θ Kt W q)
    (fun z ↦ setProj_apply b _ z)] at hne
  by_cases hxy : x ∈ M.window θ Kt W q ∧ y ∈ M.window θ Kt W q
  · rw [if_pos hxy, M.Hhat_entry] at hne
    exact M.toHopping.spread_sub_le θ Kt hτ hsupp q x.1 y.1 x.2.2 y.2.2 hxy.1 hne
  · rw [if_neg hxy] at hne; exact absurd rfl hne

/-- **Lemma S2.8 (decay of the resolvent), explicit form.** -/
theorem RModel.resolvent_decay (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (θ : ι → ℝ)
    (Kt : ℂ) {τc W : ℝ} (hτ : 0 ≤ τc) (hρ : 0 < τc + W + ‖Kt‖)
    (hsupp : ∀ s α t β ξ, τc ≤ ‖ξ‖ → M.inter s α t β ξ = 0) (q : ℂ) {z : ℂ} {η : ℝ}
    (hη : 0 < η) (hz : η ≤ |z.im|) (x y : M.Lab) :
    ‖inner ℂ (b x) (cfc (fun w : ℂ ↦ (z - w)⁻¹) (M.HW b θ Kt W q) (b y))‖
      ≤ 2 / η * Real.exp (-(Real.log (1 + η / (2 * (M.CH + 1))) / (τc + W + ‖Kt‖)
        * ‖x.1.spread θ - y.1.spread θ‖)) :=
  resolvent_entry_decay b (M.isSelfAdjoint_HW b θ Kt W q) M.CH_nonneg (M.HW_schur b θ Kt W q)
    (fun x : M.Lab ↦ x.1.spread θ) hρ
    (fun x y hne ↦ M.HW_spread_sub_le b θ Kt hτ hsupp q x y hne) hη hz x y

omit [DecidableEq ι] [Fintype A] in
/-- The `ℓ²` norm of a vector with `card ι` components is at most `√(card ι)` times the sup
norm. -/
theorem sqrt_sum_sq_le (v : ι → ℂ) :
    √(∑ r, ‖v r‖ ^ 2) ≤ √(Fintype.card ι) * ‖v‖ := by
  have h1 : ∑ r, ‖v r‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by
    calc ∑ r, ‖v r‖ ^ 2 ≤ ∑ _r : ι, ‖v‖ ^ 2 :=
          sum_le_sum fun r _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v r) 2
      _ = (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by
          rw [sum_const, card_univ, nsmul_eq_mul]
  calc √(∑ r, ‖v r‖ ^ 2) ≤ √((Fintype.card ι : ℝ) * ‖v‖ ^ 2) := Real.sqrt_le_sqrt h1
    _ = √(Fintype.card ι) * ‖v‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- **Lemma S2.8 in the form of the supplement.** For `0 < ε ≤ ε₀ < 1` and `|Im z| ≥ ε`,
`|[R_z(Ĥ_q^{(τ,W)})]_{xy}| ≤ (2/ε) e^{-γ_ε ‖G^e - Ĝ^e‖₂}` with `γ_ε = C' ε / ln(ε⁻¹)` and
`C' = ln(ε₀⁻¹) / (4 (τc + W + |K̃|) (C_H + 1) √(card ι))`. -/
theorem RModel.resolvent_decay_manuscript (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H)
    (θ : ι → ℝ) (Kt : ℂ) {τc W : ℝ} (hτ : 0 ≤ τc) (hρ : 0 < τc + W + ‖Kt‖)
    (hsupp : ∀ s α t β ξ, τc ≤ ‖ξ‖ → M.inter s α t β ξ = 0) (q : ℂ) {z : ℂ} {ε ε₀ : ℝ}
    (hε : 0 < ε) (hε₀ : ε ≤ ε₀) (hε₀1 : ε₀ < 1) (hz : ε ≤ |z.im|) (x y : M.Lab) :
    ‖inner ℂ (b x) (cfc (fun w : ℂ ↦ (z - w)⁻¹) (M.HW b θ Kt W q) (b y))‖
      ≤ 2 / ε * Real.exp (-(Real.log ε₀⁻¹
          / (4 * (τc + W + ‖Kt‖) * (M.CH + 1) * √(Fintype.card ι)) * ε / Real.log ε⁻¹
        * √(∑ r, ‖x.1.spread θ r - y.1.spread θ r‖ ^ 2))) := by
  have hC := M.CH_nonneg
  have hC1 : 0 < M.CH + 1 := by linarith
  refine (M.resolvent_decay b θ Kt hτ hρ hsupp q hε hz x y).trans ?_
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
