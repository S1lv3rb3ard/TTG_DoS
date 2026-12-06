import DosProofs.FinitePropagation

/-!
# The `L`-truncation error (Lemma 2.5)

`Ĥ_q^{(τ,W)} = P_W(q) Ĥ_q^τ P_W(q)` and `Ĥ_q^{(τ,W,L)} = P_L Ĥ_q^{(τ,W)} P_L`. If the interlayer
functions vanish for `‖ξ‖ ≥ τ` (the `τ`-truncation), then the matrix of `Ĥ_q^{(τ,W)}` has finite
range in the following sense. For a label `x = (G, sα)` let

`spread x = (rot(-θ_r) G_r for r ≠ s, and -∑_t rot(-θ_t) G_t for r = s)`,

with the sup norm `wt x`. A nonzero entry `(x, y)` of `Ĥ_q^{(τ,W)}` forces
`wt x ≤ wt y + ρ₀` with `ρ₀ = τ + W + |K̃|`, the zero label has `wt = 0`, and every label outside
`ℒ^*(L)` has `wt ≥ L`.

* `RModel.errorL_entry`: for `0 < ε ≤ 1`, `L > 0` and every `E`, `q`, the diagonal entries at
  the zero label of `δ_ε(E - Ĥ_q^{(τ,W)})` and `δ_ε(E - Ĥ_q^{(τ,W,L)})` differ by at most
  `12 (C_H + 1) ε⁻² e^{-ε L / (2 ρ₀ (C_H + 1))}`.
* `RModel.errorL`: the same bound for sums of such entries with nonnegative weights of total at
  most `1` (the functional `𝒯_N^W`).
* `RModel.errorL_manuscript`: the form of Lemma 2.5. For `0 < ε ≤ ε₀ < 1`,
  `γ_ε = C' ε / ln(ε⁻¹)` with `C' = ln(ε₀⁻¹) / (2 ρ₀ (C_H + 1))` and `γ_ε L ≥ 1`, the error is
  at most `K ε⁻³ γ_ε⁻¹ L e^{-γ_ε L}` with `K = 12 (C_H + 1) / (2 ρ₀ (C_H + 1))²`.
* `TBData.trunc_inter_supp`: the truncated data of (2.52)–(2.53) satisfy the support
  hypothesis if the cutoff function vanishes for `‖ξ‖ ≥ τ`.
-/

namespace DosProofs

open Complex Finset

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]

theorem norm_rot (φ : ℝ) (z : ℂ) : ‖rot φ z‖ = ‖z‖ := by
  unfold rot; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem rot_zero (φ : ℝ) : rot φ 0 = 0 := by unfold rot; rw [mul_zero]

theorem rot_add_vec (φ : ℝ) (z w : ℂ) : rot φ (z + w) = rot φ z + rot φ w := by
  unfold rot; ring

/-- `∑_t rot(-θ_t) G_t`. -/
noncomputable def Label.usum (θ : ι → ℝ) (x : Label ι A) : ℂ := ∑ t, rot (-θ t) (x.G t)

/-- The components `rot(-θ_r) G_r`, `r ≠ s`, completed by `-∑_t rot(-θ_t) G_t` at the own
layer `s`. -/
noncomputable def Label.spread (θ : ι → ℝ) (x : Label ι A) : ι → ℂ :=
  fun r ↦ if r = x.lay then -x.usum θ else rot (-θ r) (x.G r)

/-- The weight of a label. -/
noncomputable def Label.wt (θ : ι → ℝ) (x : Label ι A) : ℝ := ‖x.spread θ‖

/-- **Finite range.** If the interlayer functions vanish for `‖ξ‖ ≥ τc` and `x` lies in the
window, then a nonzero entry `(x, y)` of (2.35) forces `‖spread x - spread y‖ ≤ τc + W + |K̃|`. -/
theorem Hopping.spread_sub_le (M : Hopping ι A) (θ : ι → ℝ) (Kt : ℂ) {τc W : ℝ} (hτ : 0 ≤ τc)
    (hsupp : ∀ s α t β ξ, τc ≤ ‖ξ‖ → M.inter s α t β ξ = 0) (q : ℂ) (x y : Label ι A)
    (hx : x.G x.lay = 0) (hy : y.G y.lay = 0) (hxW : ‖zeta θ q Kt x‖ < W)
    (hne : M.entry q x y ≠ 0) : ‖x.spread θ - y.spread θ‖ ≤ τc + W + ‖Kt‖ := by
  have hW : 0 ≤ W := (norm_nonneg _).trans hxW.le
  have hρ : 0 ≤ τc + W + ‖Kt‖ := by positivity
  unfold Hopping.entry at hne
  by_cases hl : x.lay = y.lay
  · rw [if_pos hl] at hne
    by_cases hG : x.G = y.G
    · have : x.spread θ = y.spread θ := by
        funext r; simp only [Label.spread, Label.usum, hl, hG]
      rw [this, sub_self, norm_zero]; exact hρ
    · rw [if_neg hG] at hne; exact absurd rfl hne
  · rw [if_neg hl] at hne
    by_cases hG : ∀ t, t ≠ x.lay → t ≠ y.lay → y.G t = x.G t
    · rw [if_pos hG] at hne
      have hin : M.inter x.lay x.orb y.lay y.orb (q + y.G x.lay + ∑ t, x.G t) ≠ 0 :=
        fun h0 ↦ hne (by rw [h0, mul_zero])
      have hξτ : ‖q + y.G x.lay + ∑ t, x.G t‖ < τc := by
        by_contra hcon; exact hin (hsupp _ _ _ _ _ (not_lt.mp hcon))
      have h1 : (q + y.G x.lay + ∑ t, x.G t) - zeta θ q Kt x
          = rot (θ x.lay) (x.usum θ + rot (-θ x.lay) (y.G x.lay) + Kt) := by
        have e1 : ∀ t, rot (θ x.lay - θ t) (x.G t) = rot (θ x.lay) (rot (-θ t) (x.G t)) :=
          fun t ↦ by rw [sub_eq_add_neg, rot_add]
        have e2 : rot (θ x.lay) (rot (-θ x.lay) (y.G x.lay)) = y.G x.lay := by
          rw [← rot_add, add_neg_cancel, rot_zero_angle]
        rw [Label.usum, rot_add_vec, rot_add_vec, rot_finset_sum, e2, zeta]
        simp only [e1, Finset.sum_sub_distrib]
        ring
      have hνn : ‖x.usum θ + rot (-θ x.lay) (y.G x.lay)‖ ≤ τc + W + ‖Kt‖ := by
        have h2 : ‖x.usum θ + rot (-θ x.lay) (y.G x.lay) + Kt‖
            = ‖(q + y.G x.lay + ∑ t, x.G t) - zeta θ q Kt x‖ := by rw [h1, norm_rot]
        have h3 := norm_sub_le (q + y.G x.lay + ∑ t, x.G t) (zeta θ q Kt x)
        have h4 := norm_sub_le (x.usum θ + rot (-θ x.lay) (y.G x.lay) + Kt) Kt
        rw [add_sub_cancel_right] at h4
        linarith
      have hu : y.usum θ
          = x.usum θ + rot (-θ x.lay) (y.G x.lay) - rot (-θ y.lay) (x.G y.lay) := by
        have hterm : ∀ r, rot (-θ r) (y.G r) = rot (-θ r) (x.G r)
            + (if r = x.lay then rot (-θ r) (y.G r) else 0)
            + (if r = y.lay then -rot (-θ r) (x.G r) else 0) := by
          intro r
          by_cases hrs : r = x.lay
          · have hrt : r ≠ y.lay := fun h ↦ hl (hrs.symm.trans h)
            rw [if_pos hrs, if_neg hrt, hrs, hx, rot_zero]; ring
          · by_cases hrt : r = y.lay
            · rw [if_neg hrs, if_pos hrt, hrt, hy, rot_zero]; ring
            · rw [if_neg hrs, if_neg hrt, hG r hrs hrt]; ring
        rw [Label.usum, Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_add_distrib,
          Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', Label.usum]
        simp only [Finset.mem_univ, if_true]
        ring
      refine (pi_norm_le_iff_of_nonneg hρ).mpr fun r ↦ ?_
      rw [Pi.sub_apply]
      by_cases hrs : r = x.lay
      · have hrt : r ≠ y.lay := fun h ↦ hl (hrs.symm.trans h)
        have : x.spread θ r - y.spread θ r = -(x.usum θ + rot (-θ x.lay) (y.G x.lay)) := by
          simp only [Label.spread, if_pos hrs, if_neg hrt]; rw [hrs]; ring
        rw [this, norm_neg]; exact hνn
      · by_cases hrt : r = y.lay
        · have : x.spread θ r - y.spread θ r = x.usum θ + rot (-θ x.lay) (y.G x.lay) := by
            simp only [Label.spread, if_neg hrs, if_pos hrt]; rw [hu, hrt]; ring
          rw [this]; exact hνn
        · have : x.spread θ r - y.spread θ r = 0 := by
            simp only [Label.spread, if_neg hrs, if_neg hrt]; rw [hG r hrs hrt, sub_self]
          rw [this, norm_zero]; exact hρ
    · rw [if_neg hG] at hne; exact absurd rfl hne

theorem RModel.wt_zeroLab (M : RModel ι A) (θ : ι → ℝ) (j : ι) (α : A) :
    (M.zeroLab j α).1.wt θ = 0 := by
  have : (M.zeroLab j α).1.spread θ = 0 := by
    funext r
    simp only [Label.spread, Label.usum, RModel.zeroLab, rot_zero, Finset.sum_const_zero,
      neg_zero, ite_self, Pi.zero_apply]
  rw [Label.wt, this, norm_zero]

/-- Every label outside `ℒ^*(L)` has weight at least `L`. -/
theorem RModel.le_wt_of_notMem_cutoff (M : RModel ι A) (θ : ι → ℝ) {L : ℝ} (hL : 0 < L)
    (x : M.Lab) (hx : x ∉ M.cutoff L) : L ≤ x.1.wt θ := by
  have : ∃ t, L ≤ ‖x.1.G t‖ := by
    by_contra hcon
    refine hx fun t ↦ ?_
    by_contra hlt
    exact hcon ⟨t, not_lt.mp hlt⟩
  obtain ⟨t, ht⟩ := this
  have htl : t ≠ x.1.lay := fun h ↦ by
    rw [h, x.2.2, norm_zero] at ht; linarith
  calc L ≤ ‖x.1.G t‖ := ht
    _ = ‖x.1.spread θ t‖ := by simp only [Label.spread, if_neg htl, norm_rot]
    _ ≤ ‖x.1.spread θ‖ := norm_le_pi_norm _ t

section Hilbert

variable [Fintype A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The matrix of `Ĥ_q^{(τ,W)}` has range `τc + W + |K̃|` with respect to the weight. -/
theorem RModel.HW_range (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (θ : ι → ℝ) (Kt : ℂ)
    {τc W : ℝ} (hτ : 0 ≤ τc) (hsupp : ∀ s α t β ξ, τc ≤ ‖ξ‖ → M.inter s α t β ξ = 0) (q : ℂ)
    (x y : M.Lab) (hne : inner ℂ (b x) (M.HW b θ Kt W q (b y)) ≠ 0) :
    x.1.wt θ ≤ y.1.wt θ + (τc + W + ‖Kt‖) := by
  classical
  unfold RModel.HW at hne
  rw [inner_proj_mul_mul b (setProj_isSelfAdjoint b _) (fun z ↦ z ∈ M.window θ Kt W q)
    (fun z ↦ setProj_apply b _ z)] at hne
  by_cases hxy : x ∈ M.window θ Kt W q ∧ y ∈ M.window θ Kt W q
  · rw [if_pos hxy, M.Hhat_entry] at hne
    have h := M.toHopping.spread_sub_le θ Kt hτ hsupp q x.1 y.1 x.2.2 y.2.2 hxy.1 hne
    have := norm_le_norm_add_norm_sub' (x.1.spread θ) (y.1.spread θ)
    unfold Label.wt; linarith
  · rw [if_neg hxy] at hne; exact absurd rfl hne

/-- **Lemma 2.5 for one diagonal entry.** -/
theorem RModel.errorL_entry (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (θ : ι → ℝ) (Kt : ℂ)
    {τc W : ℝ} (hτ : 0 ≤ τc) (hρ : 0 < τc + W + ‖Kt‖)
    (hsupp : ∀ s α t β ξ, τc ≤ ‖ξ‖ → M.inter s α t β ξ = 0) (q : ℂ) (j : ι) (α : A) {L : ℝ}
    (hL : 0 < L) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (E : ℝ) :
    ‖inner ℂ (b (M.zeroLab j α))
          (cfc (fun x : ℝ ↦ gauss ε (E - x)) (M.HW b θ Kt W q) (b (M.zeroLab j α)))
        - inner ℂ (b (M.zeroLab j α))
          (cfc (fun x : ℝ ↦ gauss ε (E - x)) (M.HWL b θ Kt W L q) (b (M.zeroLab j α)))‖
      ≤ 12 * (M.CH + 1) / ε ^ 2
        * Real.exp (-(ε * L / (2 * (τc + W + ‖Kt‖) * (M.CH + 1)))) :=
  gauss_diag_proj_sub_le b (M.isSelfAdjoint_HW b θ Kt W q) M.CH_nonneg (M.norm_HW_le b θ Kt W q)
    (M.cutoff L) (fun x ↦ x.1.wt θ) hρ (M.zeroLab j α)
    (fun x y hne ↦ M.HW_range b θ Kt hτ hsupp q x y hne) hL
    (fun x hx ↦ by
      by_contra hcon
      have := M.le_wt_of_notMem_cutoff θ hL x hcon
      rw [M.wt_zeroLab, zero_add] at hx
      linarith) hε hε1 E

/-- **Lemma 2.5 (`L`-truncation error), explicit form.** A sum of diagonal entries at zero
labels with nonnegative weights of total at most `1`, at arbitrary momenta `q i` and valley
points `Kt i` with `|Kt i| ≤ K`. -/
theorem RModel.errorL (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (θ : ι → ℝ) {τc W K : ℝ}
    (hτ : 0 ≤ τc) (hτW : 0 < τc + W)
    (hsupp : ∀ s α t β ξ, τc ≤ ‖ξ‖ → M.inter s α t β ξ = 0) {κ : Type*} (s : Finset κ)
    (wt : κ → ℝ) (hw : ∀ i ∈ s, 0 ≤ wt i) (hsum : ∑ i ∈ s, wt i ≤ 1) (q Kt : κ → ℂ)
    (hK : ∀ i ∈ s, ‖Kt i‖ ≤ K) (j : κ → ι) (α : κ → A) {L : ℝ} (hL : 0 < L) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (E : ℝ) :
    ‖∑ i ∈ s, (wt i : ℂ) * inner ℂ (b (M.zeroLab (j i) (α i)))
          (cfc (fun x : ℝ ↦ gauss ε (E - x)) (M.HW b θ (Kt i) W (q i))
            (b (M.zeroLab (j i) (α i))))
        - ∑ i ∈ s, (wt i : ℂ) * inner ℂ (b (M.zeroLab (j i) (α i)))
          (cfc (fun x : ℝ ↦ gauss ε (E - x)) (M.HWL b θ (Kt i) W L (q i))
            (b (M.zeroLab (j i) (α i))))‖
      ≤ 12 * (M.CH + 1) / ε ^ 2 * Real.exp (-(ε * L / (2 * (τc + W + K) * (M.CH + 1)))) := by
  have hC := M.CH_nonneg
  refine weighted_sum_sub_le s wt _ _ _ hw hsum (by positivity) fun i hi ↦ ?_
  have hρi : 0 < τc + W + ‖Kt i‖ := by positivity
  refine (M.errorL_entry b θ (Kt i) hτ hρi hsupp (q i) (j i) (α i) hL hε hε1 E).trans ?_
  have hKi := hK i hi
  have h0 : 0 ≤ 12 * (M.CH + 1) / ε ^ 2 := by positivity
  refine mul_le_mul_of_nonneg_left ?_ h0
  rw [Real.exp_le_exp, neg_le_neg_iff]
  have hnum : 0 ≤ ε * L := by positivity
  exact div_le_div_of_nonneg_left hnum (by positivity) (by gcongr)

end Hilbert

/-- The elementary inequality behind the form of Lemma 2.5: for `0 < ε ≤ ε₀ < 1`,
`γ = c₀ ln(ε₀⁻¹) ε / ln(ε⁻¹)` and `γ L ≥ 1`,
`ε⁻² e^{-c₀ ε L} ≤ c₀² ε⁻³ γ⁻¹ L e^{-γ L}`. -/
theorem errorL_bound_manuscript {c₀ ε ε₀ L : ℝ} (hc : 0 < c₀) (hε : 0 < ε) (hε₀ : ε ≤ ε₀)
    (hε₀1 : ε₀ < 1)
    (hγL : 1 ≤ c₀ * Real.log ε₀⁻¹ * ε / Real.log ε⁻¹ * L) :
    1 / ε ^ 2 * Real.exp (-(ε * L * c₀))
      ≤ c₀ ^ 2 * (1 / ε ^ 3 * (c₀ * Real.log ε₀⁻¹ * ε / Real.log ε⁻¹)⁻¹ * L
        * Real.exp (-(c₀ * Real.log ε₀⁻¹ * ε / Real.log ε⁻¹ * L))) := by
  have hε₀pos : 0 < ε₀ := hε.trans_le hε₀
  have hl₀ : 0 < Real.log ε₀⁻¹ := Real.log_pos ((one_lt_inv₀ hε₀pos).mpr hε₀1)
  have hll : Real.log ε₀⁻¹ ≤ Real.log ε⁻¹ :=
    Real.log_le_log (inv_pos.mpr hε₀pos) ((inv_le_inv₀ hε₀pos hε).mpr hε₀)
  have hl : 0 < Real.log ε⁻¹ := hl₀.trans_le hll
  have hε1 : ε ≤ 1 := (hε₀.trans hε₀1.le)
  set γ := c₀ * Real.log ε₀⁻¹ * ε / Real.log ε⁻¹ with hγ
  have hγ0 : 0 < γ := by positivity
  have hγle : γ ≤ c₀ * ε := by
    rw [hγ, div_le_iff₀ hl]
    have := mul_le_mul_of_nonneg_left hll (mul_pos hc hε).le
    nlinarith
  have hL : 0 < L := by
    by_contra hcon
    have : γ * L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hγ0.le (not_lt.mp hcon)
    linarith
  have hexp : Real.exp (-(ε * L * c₀)) ≤ Real.exp (-(γ * L)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have := mul_le_mul_of_nonneg_right hγle hL.le
    linarith
  -- `1/ε² ≤ c₀² ε⁻³ γ⁻¹ L`
  have h1 : 1 / γ ≤ L := by rw [div_le_iff₀ hγ0]; linarith
  have h2 : 1 / (c₀ * ε) ≤ 1 / γ := one_div_le_one_div_of_le hγ0 hγle
  have h3 : 1 / (c₀ * ε) ^ 2 ≤ γ⁻¹ * L := by
    have h4 : 0 < 1 / (c₀ * ε) := by positivity
    calc 1 / (c₀ * ε) ^ 2 = 1 / (c₀ * ε) * (1 / (c₀ * ε)) := by ring
      _ ≤ 1 / γ * L := mul_le_mul h2 (h2.trans h1) h4.le (by positivity)
      _ = γ⁻¹ * L := by rw [one_div]
  have h5 : 1 / ε ^ 2 ≤ c₀ ^ 2 * (1 / ε ^ 3 * γ⁻¹ * L) := by
    have h6 : 1 / ε ^ 2 ≤ 1 / ε ^ 5 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one hε.le hε1 (by norm_num))
    have h7 : c₀ ^ 2 * (1 / ε ^ 3 * (1 / (c₀ * ε) ^ 2)) = 1 / ε ^ 5 := by
      field_simp
    have h8 : c₀ ^ 2 * (1 / ε ^ 3 * (1 / (c₀ * ε) ^ 2)) ≤ c₀ ^ 2 * (1 / ε ^ 3 * (γ⁻¹ * L)) := by
      gcongr
    calc 1 / ε ^ 2 ≤ 1 / ε ^ 5 := h6
      _ = c₀ ^ 2 * (1 / ε ^ 3 * (1 / (c₀ * ε) ^ 2)) := h7.symm
      _ ≤ c₀ ^ 2 * (1 / ε ^ 3 * (γ⁻¹ * L)) := h8
      _ = c₀ ^ 2 * (1 / ε ^ 3 * γ⁻¹ * L) := by ring
  calc 1 / ε ^ 2 * Real.exp (-(ε * L * c₀))
      ≤ c₀ ^ 2 * (1 / ε ^ 3 * γ⁻¹ * L) * Real.exp (-(γ * L)) :=
        mul_le_mul h5 hexp (Real.exp_pos _).le (by positivity)
    _ = c₀ ^ 2 * (1 / ε ^ 3 * γ⁻¹ * L * Real.exp (-(γ * L))) := by ring

section Hilbert

variable [Fintype A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Lemma 2.5 (`L`-truncation error) in the form of the manuscript.** Let `ρ₀ = τc + W + K`
and `c₀ = 1 / (2 ρ₀ (C_H + 1))`. For `0 < ε ≤ ε₀ < 1`, `γ_ε = C' ε / ln(ε⁻¹)` with
`C' = c₀ ln(ε₀⁻¹)`, and all `L` with `γ_ε L ≥ 1`, the error is at most
`12 (C_H + 1) c₀² · ε⁻³ γ_ε⁻¹ L e^{-γ_ε L}`, for all `E`. -/
theorem RModel.errorL_manuscript (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (θ : ι → ℝ)
    {τc W K : ℝ} (hτ : 0 ≤ τc) (hτW : 0 < τc + W) (hK0 : 0 ≤ K)
    (hsupp : ∀ s α t β ξ, τc ≤ ‖ξ‖ → M.inter s α t β ξ = 0) {κ : Type*} (s : Finset κ)
    (wt : κ → ℝ) (hw : ∀ i ∈ s, 0 ≤ wt i) (hsum : ∑ i ∈ s, wt i ≤ 1) (q Kt : κ → ℂ)
    (hK : ∀ i ∈ s, ‖Kt i‖ ≤ K) (j : κ → ι) (α : κ → A) {ε ε₀ L : ℝ} (hε : 0 < ε)
    (hε₀ : ε ≤ ε₀) (hε₀1 : ε₀ < 1)
    (hγL : 1 ≤ 1 / (2 * (τc + W + K) * (M.CH + 1)) * Real.log ε₀⁻¹ * ε / Real.log ε⁻¹ * L)
    (E : ℝ) :
    ‖∑ i ∈ s, (wt i : ℂ) * inner ℂ (b (M.zeroLab (j i) (α i)))
          (cfc (fun x : ℝ ↦ gauss ε (E - x)) (M.HW b θ (Kt i) W (q i))
            (b (M.zeroLab (j i) (α i))))
        - ∑ i ∈ s, (wt i : ℂ) * inner ℂ (b (M.zeroLab (j i) (α i)))
          (cfc (fun x : ℝ ↦ gauss ε (E - x)) (M.HWL b θ (Kt i) W L (q i))
            (b (M.zeroLab (j i) (α i))))‖
      ≤ 12 * (M.CH + 1) * (1 / (2 * (τc + W + K) * (M.CH + 1))) ^ 2
        * (1 / ε ^ 3
          * (1 / (2 * (τc + W + K) * (M.CH + 1)) * Real.log ε₀⁻¹ * ε / Real.log ε⁻¹)⁻¹ * L
          * Real.exp (-(1 / (2 * (τc + W + K) * (M.CH + 1)) * Real.log ε₀⁻¹ * ε / Real.log ε⁻¹
            * L))) := by
  have hC := M.CH_nonneg
  have hρ : 0 < 2 * (τc + W + K) * (M.CH + 1) := by positivity
  have hc : 0 < 1 / (2 * (τc + W + K) * (M.CH + 1)) := by positivity
  have hε1 : ε ≤ 1 := hε₀.trans hε₀1.le
  have hL : 0 < L := by
    by_contra hcon
    have hε₀pos : 0 < ε₀ := hε.trans_le hε₀
    have hl₀ : 0 < Real.log ε₀⁻¹ := Real.log_pos ((one_lt_inv₀ hε₀pos).mpr hε₀1)
    have hl : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε).mpr (hε₀.trans_lt hε₀1))
    have h0 : 0 ≤ 1 / (2 * (τc + W + K) * (M.CH + 1)) * Real.log ε₀⁻¹ * ε / Real.log ε⁻¹ := by
      positivity
    have := mul_nonpos_of_nonneg_of_nonpos h0 (not_lt.mp hcon)
    linarith
  refine (M.errorL b θ hτ hτW hsupp s wt hw hsum q Kt hK j α hL hε hε1 E).trans ?_
  have key := errorL_bound_manuscript hc hε hε₀ hε₀1 hγL
  have e1 : ε * L / (2 * (τc + W + K) * (M.CH + 1))
      = ε * L * (1 / (2 * (τc + W + K) * (M.CH + 1))) := by ring
  rw [e1]
  calc 12 * (M.CH + 1) / ε ^ 2
        * Real.exp (-(ε * L * (1 / (2 * (τc + W + K) * (M.CH + 1)))))
      = 12 * (M.CH + 1) * (1 / ε ^ 2
        * Real.exp (-(ε * L * (1 / (2 * (τc + W + K) * (M.CH + 1)))))) := by ring
    _ ≤ 12 * (M.CH + 1) * ((1 / (2 * (τc + W + K) * (M.CH + 1))) ^ 2 * _) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

end Hilbert

/-- The truncated data of (2.52)–(2.53) satisfy the support hypothesis of the `L` error if the
cutoff function `g` vanishes for `‖ξ‖ ≥ r`. -/
theorem TBData.trunc_inter_supp {ι A : Type*} [Fintype ι] (D : TBData ι A) (r : ℝ) (g : ℂ → ℝ)
    (hg : ∀ ξ, 0 ≤ g ξ ∧ g ξ ≤ 1) (hg0 : ∀ ξ, r ≤ ‖ξ‖ → g ξ = 0) :
    ∀ s α t β ξ, r ≤ ‖ξ‖ → (D.trunc r g hg).toRModel.inter s α t β ξ = 0 := by
  intro s α t β ξ h
  show (g ξ : ℂ) * D.hhat s α t β ξ = 0
  rw [hg0 ξ h, Complex.ofReal_zero, zero_mul]

end DosProofs
