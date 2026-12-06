import Mathlib.Analysis.Complex.LocallyUniformLimit
import DosProofs.AnalyticFamily
import DosProofs.Continuity

/-!
# Analytic continuation of the reciprocal Hamiltonian in the momentum (Lemma S2.7)

The momentum `q` is continued along a complex line `q + w v`, `w ∈ ℂ`, where `v` is a vector of
the plane (below a reciprocal lattice vector of the layer `j`).

* `majorant Di F q x y`: the bound of the modulus of the entry (2.35) by an intralayer constant
  and an interlayer function. It is symmetric on the labels `Ω*` (`majorant_symm`) and has
  bounded row sums (`majorant_row_le`).
* `TBData.intraC`: the lattice Fourier series `h̃` at the complex momentum `p + w v`. It is
  holomorphic and bounded for `|Im w| ‖v‖ < γ₁/2` (`differentiableOn_intraC`,
  `norm_intraC_le`), which follows from the decay of the intralayer hopping (Assumption 2.4).
* `TBData.Ext`: an extension `ĥ(ξ + iζ)` of the transforms of the interlayer hopping functions
  to complex momenta with `‖ζ‖ < γ₀`, holomorphic along complex lines and with
  `|ĥ(ξ + iζ)| ≤ C e^{-γ‖ξ‖}` there. This is the property of `ĥ` that the proof of Lemma S2.7
  uses.
* `TBData.Tc`: the continued operator `Ĥ_{q + w v}`. For real `w` it is `Ĥ_{q + w v}`
  (`Tc_real`); it is a `StripFamily` of width `ρ_m/‖v‖`, `ρ_m = min(γ₁/2, γ₀)`, with the bound
  `X.CC` (`stripFamily_Tc`).
* `TBData.exists_unitary_Tc`: for `v ∈ ℛ_j^*`, `Ĥ_{q+(w+1)v} = V⋆ Ĥ_{q+wv} V` with a unitary
  `V` that maps the basis vector of the zero label `(0, jα)` to itself.
* `TBData.stripPeriodic_diag`: **Lemma S2.7, Corollaries S2.1 and S2.2 for `δ_ε`.** The
  function `x ↦ [δ_ε(E - Ĥ_{q + x v})]_{(0,jα)}^{(0,jα)}`, `v ∈ ℛ_j^*`, is the restriction of a
  `1`-periodic function that is holomorphic for `|Im w| ≤ ρ_g` and bounded there by
  `2 e^{1/2}/(ε √(2π))`, for every `ρ_g < ρ_m/(2‖v‖)` with `(2 X.CC ‖v‖/ρ_m) ρ_g ≤ ε`.
-/

namespace DosProofs

open Complex ComplexConjugate Finset

section majorant

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The bound of the modulus of an entry (2.35): `Di` for an intralayer entry and
`F(q + G_j' + ∑_t G_t)` for an interlayer entry. -/
noncomputable def majorant (Di : ℝ) (F : ℂ → ℝ) (q : ℂ) (x y : Label ι A) : ℝ :=
  (if x.lay = y.lay ∧ x.G = y.G then Di else 0)
    + (if x.lay ≠ y.lay ∧ ∀ t, t ≠ x.lay → t ≠ y.lay → y.G t = x.G t then
        F (q + y.G x.lay + ∑ t, x.G t) else 0)

theorem Hopping.norm_entry_le_majorant (N : Hopping ι A) {Di : ℝ} (F : ℂ → ℝ)
    (hintra : ∀ s α β p, ‖N.intra s α β p‖ ≤ Di)
    (hinter : ∀ s α t β ξ, ‖N.c s * N.c t * N.inter s α t β ξ‖ ≤ F ξ) (q : ℂ)
    (x y : Label ι A) : ‖N.entry q x y‖ ≤ majorant Di F q x y :=
  N.norm_entry_le_gen F hintra hinter q x y

/-- Hopping data whose entries have the modulus `majorant Di F`. -/
def majHopping (ι A : Type*) (Di : ℝ) (F : ℂ → ℝ) : Hopping ι A where
  τ := fun _ _ ↦ 0
  c := fun _ ↦ 1
  intra := fun _ _ _ _ ↦ (Di : ℂ)
  inter := fun _ _ _ _ ξ ↦ (F ξ : ℂ)

theorem norm_majHopping_entry {Di : ℝ} {F : ℂ → ℝ} (hDi : 0 ≤ Di) (hF : ∀ ξ, 0 ≤ F ξ) (q : ℂ)
    (x y : Label ι A) : ‖(majHopping ι A Di F).entry q x y‖ = majorant Di F q x y := by
  classical
  unfold Hopping.entry majorant majHopping
  by_cases hl : x.lay = y.lay
  · by_cases hG : x.G = y.G
    · simp [hl, hG, abs_of_nonneg hDi]
    · simp [hl, hG]
  · by_cases h3 : ∀ t, t ≠ x.lay → t ≠ y.lay → y.G t = x.G t
    · simp only [hl, ite_false, false_and, zero_add, ne_eq, not_false_eq_true, true_and]
      simp only [eq_true h3, ite_true]
      simp [dot, abs_of_nonneg (hF _)]
    · simp [hl, h3]

/-- The majorant is symmetric on the labels `Ω*`. -/
theorem majorant_symm (Di : ℝ) (F : ℂ → ℝ) (q : ℂ) {x y : Label ι A} (hx0 : x.G x.lay = 0)
    (hy0 : y.G y.lay = 0) : majorant Di F q y x = majorant Di F q x y := by
  classical
  unfold majorant
  by_cases hl : x.lay = y.lay
  · have hl' : y.lay = x.lay := hl.symm
    by_cases hG : x.G = y.G
    · have hG' : y.G = x.G := hG.symm
      simp only [hl, hG, and_self, ite_true, ne_eq, not_true_eq_false, false_and, ite_false]
    · have hG' : ¬y.G = x.G := fun h ↦ hG h.symm
      simp only [hl, hG, hG', and_false, ite_false, ne_eq, not_true_eq_false, false_and]
  · have hl' : ¬y.lay = x.lay := fun h ↦ hl h.symm
    have h3iff : (∀ t, t ≠ y.lay → t ≠ x.lay → x.G t = y.G t)
        ↔ ∀ t, t ≠ x.lay → t ≠ y.lay → y.G t = x.G t :=
      ⟨fun h t h1 h2 ↦ (h t h2 h1).symm, fun h t h1 h2 ↦ (h t h2 h1).symm⟩
    simp only [hl, hl', false_and, ite_false, zero_add, ne_eq, not_false_eq_true, true_and,
      h3iff]
    by_cases h3 : ∀ t, t ≠ x.lay → t ≠ y.lay → y.G t = x.G t
    · simp only [eq_true h3, ite_true]
      have hmom : q + x.G y.lay + ∑ t, y.G t = q + y.G x.lay + ∑ t, x.G t := by
        have hD : ∀ t, y.G t - x.G t
            = (if t = x.lay then y.G x.lay else 0) + (if t = y.lay then -x.G y.lay else 0) := by
          intro t
          by_cases h1 : t = x.lay
          · subst h1
            simp [hx0, hl]
          · by_cases h2 : t = y.lay
            · subst h2
              simp [hy0, h1]
            · simp [h1, h2, h3 t h1 h2]
        have hsum : ∑ t, y.G t - ∑ t, x.G t = y.G x.lay - x.G y.lay := by
          rw [← sum_sub_distrib]
          simp only [hD, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
          ring
        linear_combination hsum
      rw [hmom]
    · simp only [eq_false h3, ite_false]

variable [Fintype A]

/-- The row sums of the majorant on the labels of the lattices `Λ t`. -/
theorem majorant_row_le (Λ : ι → AddSubgroup ℂ) {Di S : ℝ} (F : ℂ → ℝ) (hDi : 0 ≤ Di)
    (hF : ∀ ξ, 0 ≤ F ξ) (hS : ∀ t p, ∀ s : Finset (Λ t), ∑ g ∈ s, F (p + (g : ℂ)) ≤ S) (q : ℂ)
    (x : {x : Label ι A // (∀ t, x.G t ∈ Λ t) ∧ x.G x.lay = 0})
    (s : Finset {x : Label ι A // (∀ t, x.G t ∈ Λ t) ∧ x.G x.lay = 0}) :
    ∑ y ∈ s, majorant Di F q x.1 y.1
      ≤ Fintype.card A * Di + Fintype.card ι * (Fintype.card A * S) := by
  have h := (majHopping ι A Di F).row_le_gen Λ F hDi hF
    (fun _ _ _ _ ↦ by simp [majHopping, abs_of_nonneg hDi])
    (fun _ _ _ _ ξ ↦ by simp [majHopping, abs_of_nonneg (hF ξ)]) hS q x s
  refine le_trans (le_of_eq (sum_congr rfl fun y _ ↦ ?_)) h
  rw [norm_majHopping_entry hDi hF]

/-- The column sums of the majorant on the labels of the lattices `Λ t`. -/
theorem majorant_col_le (Λ : ι → AddSubgroup ℂ) {Di S : ℝ} (F : ℂ → ℝ) (hDi : 0 ≤ Di)
    (hF : ∀ ξ, 0 ≤ F ξ) (hS : ∀ t p, ∀ s : Finset (Λ t), ∑ g ∈ s, F (p + (g : ℂ)) ≤ S) (q : ℂ)
    (y : {x : Label ι A // (∀ t, x.G t ∈ Λ t) ∧ x.G x.lay = 0})
    (s : Finset {x : Label ι A // (∀ t, x.G t ∈ Λ t) ∧ x.G x.lay = 0}) :
    ∑ x ∈ s, majorant Di F q x.1 y.1
      ≤ Fintype.card A * Di + Fintype.card ι * (Fintype.card A * S) := by
  refine le_trans (le_of_eq (sum_congr rfl fun x _ ↦ ?_)) (majorant_row_le Λ F hDi hF hS q y s)
  exact majorant_symm Di F q y.2.2 x.2.2

end majorant

namespace TBData

variable {ι A : Type*}

theorem dot_real_mul_left (x : ℝ) (v z : ℂ) : dot ((x : ℂ) * v) z = x * dot v z := by
  simp only [dot, mul_re, mul_im, ofReal_re, ofReal_im]; ring

/-- The lattice Fourier series `h̃` at the complex momentum `p + w v`:
`∑_R e^{-i p·(R+τ_α-τ_β)} e^{-i w v·(R+τ_α-τ_β)} h_R`. -/
noncomputable def intraC (D : TBData ι A) (v w : ℂ) (t : ι) (α β : A) (p : ℂ) : ℂ :=
  ∑' n : ℤ × ℤ, exp (-(I * dot p (pt (D.a₁ t) (D.a₂ t) n + (D.τ t α - D.τ t β))))
    * (exp (-(I * w * dot v (pt (D.a₁ t) (D.a₂ t) n + (D.τ t α - D.τ t β)))) * D.hin t α β n)

theorem intraC_real (D : TBData ι A) (v : ℂ) (x : ℝ) (t : ι) (α β : A) (p : ℂ) :
    D.intraC v x t α β p = D.intra t α β (p + x * v) := by
  unfold intraC intra
  refine tsum_congr fun n ↦ ?_
  rw [← mul_assoc, ← exp_add, dot_add_left, dot_real_mul_left]
  congr 2
  push_cast; ring

theorem intraC_add_one (D : TBData ι A) (v w : ℂ) (t : ι) (α β : A) (p : ℂ) :
    D.intraC v (w + 1) t α β p = D.intraC v w t α β (p + v) := by
  unfold intraC
  refine tsum_congr fun n ↦ ?_
  rw [← mul_assoc, ← exp_add, ← mul_assoc, ← exp_add, dot_add_left]
  congr 2
  push_cast; ring

theorem intraC_qp (D : TBData ι A) (v w : ℂ) (t : ι) (α β : A) (p : ℂ) (m : ℤ × ℤ) :
    D.intraC v w t α β (p - pt (D.b₁ t) (D.b₂ t) m)
      = exp (I * dot (pt (D.b₁ t) (D.b₂ t) m) (D.τ t α - D.τ t β)) * D.intraC v w t α β p :=
  intra_quasiperiodic (fun n ↦ pt (D.a₁ t) (D.a₂ t) n)
    (fun n ↦ exp (-(I * w * dot v (pt (D.a₁ t) (D.a₂ t) n + (D.τ t α - D.τ t β))))
      * D.hin t α β n) (D.τ t α - D.τ t β) _ (fun n ↦ D.exp_dot_lattice t m n) p

theorem lattice_sum_half_le (D : TBData ι A) (t : ι) (s : Finset (ℤ × ℤ)) :
    ∑ n ∈ s, Real.exp (-(D.γ₁ / 2 * ‖pt (D.a₁ t) (D.a₂ t) n‖))
      ≤ sumK (D.γ₁ / 2) (sepConst (D.a₁ t) (D.a₂ t)) :=
  discrete_sum_finset _ (sepConst_pos (D.hA t)) (fun _ _ h ↦ sepConst_le_norm_sub (D.hA t) h)
    (half_pos D.γ₁_pos) s

variable [Fintype ι] [Fintype A]

theorem norm_intraC_term_le (D : TBData ι A) {v w : ℂ} (hw : |w.im| * ‖v‖ ≤ D.γ₁ / 2) (t : ι)
    (α β : A) (n : ℤ × ℤ) :
    ‖exp (-(I * w * dot v (pt (D.a₁ t) (D.a₂ t) n + (D.τ t α - D.τ t β)))) * D.hin t α β n‖
      ≤ D.Cin * Real.exp (D.γ₁ / 2 * D.τdiam)
        * Real.exp (-(D.γ₁ / 2 * ‖pt (D.a₁ t) (D.a₂ t) n‖)) := by
  obtain ⟨Xn, hX⟩ : ∃ Xn, Xn = pt (D.a₁ t) (D.a₂ t) n + (D.τ t α - D.τ t β) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ‖pt (D.a₁ t) (D.a₂ t) n‖ := ⟨_, rfl⟩
  rw [← hX, ← hP]
  have hγ := D.γ₁_pos
  have h1 : ‖exp (-(I * w * dot v Xn))‖ = Real.exp (w.im * dot v Xn) := by
    rw [Complex.norm_exp]
    congr 1
    simp [mul_re, mul_im]
  have hb : ‖Xn‖ ≤ P + D.τdiam := by
    rw [hX, hP]
    exact (norm_add_le _ _).trans (by gcongr; exact D.τdiam_le t α β)
  have h2 : w.im * dot v Xn ≤ D.γ₁ / 2 * (P + D.τdiam) := by
    calc w.im * dot v Xn ≤ |w.im * dot v Xn| := le_abs_self _
      _ = |w.im| * |dot v Xn| := abs_mul _ _
      _ ≤ |w.im| * (‖v‖ * ‖Xn‖) := mul_le_mul_of_nonneg_left (abs_dot_le v Xn) (abs_nonneg _)
      _ = |w.im| * ‖v‖ * ‖Xn‖ := by ring
      _ ≤ D.γ₁ / 2 * ‖Xn‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ ≤ D.γ₁ / 2 * (P + D.τdiam) := mul_le_mul_of_nonneg_left hb (by positivity)
  have e : Real.exp (D.γ₁ / 2 * (P + D.τdiam)) * Real.exp (-(D.γ₁ * P))
      = Real.exp (D.γ₁ / 2 * D.τdiam) * Real.exp (-(D.γ₁ / 2 * P)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hle := D.hin_le t α β n
  rw [← hP] at hle
  rw [norm_mul, h1]
  calc Real.exp (w.im * dot v Xn) * ‖D.hin t α β n‖
      ≤ Real.exp (D.γ₁ / 2 * (P + D.τdiam)) * (D.Cin * Real.exp (-(D.γ₁ * P))) :=
        mul_le_mul (Real.exp_le_exp.mpr h2) hle (norm_nonneg _) (Real.exp_pos _).le
    _ = D.Cin * (Real.exp (D.γ₁ / 2 * (P + D.τdiam)) * Real.exp (-(D.γ₁ * P))) := by ring
    _ = D.Cin * Real.exp (D.γ₁ / 2 * D.τdiam) * Real.exp (-(D.γ₁ / 2 * P)) := by rw [e]; ring

/-- A bound of the continued intralayer functions. -/
noncomputable def CiC (D : TBData ι A) : ℝ :=
  ∑ t, D.Cin * Real.exp (D.γ₁ / 2 * D.τdiam) * sumK (D.γ₁ / 2) (sepConst (D.a₁ t) (D.a₂ t))

theorem CiC_nonneg (D : TBData ι A) : 0 ≤ D.CiC :=
  Finset.sum_nonneg fun t _ ↦ mul_nonneg (mul_nonneg D.Cin_nonneg (Real.exp_pos _).le)
    (sumK_nonneg _ _)

/-- `|h̃(p + w v)| ≤ D.CiC` for `|Im w| ‖v‖ ≤ γ₁/2`. -/
theorem norm_intraC_le (D : TBData ι A) {v w : ℂ} (hw : |w.im| * ‖v‖ ≤ D.γ₁ / 2) (t : ι)
    (α β : A) (p : ℂ) : ‖D.intraC v w t α β p‖ ≤ D.CiC := by
  have h := (norm_tsum_phase_le
    (fun n : ℤ × ℤ ↦ exp (-(I * dot p (pt (D.a₁ t) (D.a₂ t) n + (D.τ t α - D.τ t β)))))
    (fun n ↦ exp (-(I * w * dot v (pt (D.a₁ t) (D.a₂ t) n + (D.τ t α - D.τ t β))))
      * D.hin t α β n)
    (fun n ↦ Real.exp (-(D.γ₁ / 2 * ‖pt (D.a₁ t) (D.a₂ t) n‖)))
    (fun _ ↦ norm_exp_neg_I_mul _) (mul_nonneg D.Cin_nonneg (Real.exp_pos _).le)
    (fun _ ↦ (Real.exp_pos _).le) (D.lattice_sum_half_le t)
    (D.norm_intraC_term_le hw t α β)).2
  refine h.trans ?_
  exact Finset.single_le_sum (f := fun t ↦ D.Cin * Real.exp (D.γ₁ / 2 * D.τdiam)
      * sumK (D.γ₁ / 2) (sepConst (D.a₁ t) (D.a₂ t)))
    (fun _ _ ↦ mul_nonneg (mul_nonneg D.Cin_nonneg (Real.exp_pos _).le) (sumK_nonneg _ _))
    (Finset.mem_univ t)

theorem isOpen_vstrip (v : ℂ) (ρ : ℝ) : IsOpen {w : ℂ | |w.im| * ‖v‖ < ρ} :=
  isOpen_lt ((continuous_abs.comp Complex.continuous_im).mul continuous_const) continuous_const

/-- `w ↦ h̃(p + w v)` is holomorphic for `|Im w| ‖v‖ < γ₁/2`. -/
theorem differentiableOn_intraC (D : TBData ι A) (v : ℂ) (t : ι) (α β : A) (p : ℂ) :
    DifferentiableOn ℂ (fun w ↦ D.intraC v w t α β p) {w | |w.im| * ‖v‖ < D.γ₁ / 2} := by
  unfold intraC
  refine differentiableOn_tsum_of_summable_norm
    (u := fun n : ℤ × ℤ ↦ D.Cin * Real.exp (D.γ₁ / 2 * D.τdiam)
      * Real.exp (-(D.γ₁ / 2 * ‖pt (D.a₁ t) (D.a₂ t) n‖))) ?_ (fun n ↦ ?_) (isOpen_vstrip v _)
    (fun n w hw ↦ ?_)
  · exact (summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le) (D.lattice_sum_half_le t)).mul_left _
  · exact (Differentiable.differentiableOn (by fun_prop))
  · rw [norm_mul, norm_exp_neg_I_mul, one_mul]
    exact D.norm_intraC_term_le (le_of_lt hw) t α β n

/-- **Extension of the transforms `ĥ` to complex momenta.** `hhatE s α t β ξ ζ` is
`ĥ_{tβ}^{sα}(ξ + iζ)` for `‖ζ‖ < γ₀`: it is holomorphic along the complex lines
`w ↦ ξ + w v`, and `|ĥ(ξ + iζ)| ≤ Cc e^{-γc ‖ξ‖}`. -/
structure Ext (D : TBData ι A) where
  hhatE : ι → A → ι → A → ℂ → ℂ → ℂ
  γ₀ : ℝ
  γc : ℝ
  Cc : ℝ
  γ₀_pos : 0 < γ₀
  γc_pos : 0 < γc
  Cc_nonneg : 0 ≤ Cc
  hhatE_zero : ∀ s α t β ξ, hhatE s α t β ξ 0 = D.hhat s α t β ξ
  hhatE_diff : ∀ s α t β (ξ v : ℂ), DifferentiableOn ℂ
    (fun w : ℂ ↦ hhatE s α t β (ξ + (w.re : ℂ) * v) ((w.im : ℂ) * v)) {w | |w.im| * ‖v‖ < γ₀}
  hhatE_le : ∀ s α t β ξ ζ, ‖ζ‖ < γ₀ → ‖hhatE s α t β ξ ζ‖ ≤ Cc * Real.exp (-(γc * ‖ξ‖))

/-- The width `ρ_m = min(γ₁/2, γ₀)` of the strip of the momentum. -/
noncomputable def Ext.ρm {D : TBData ι A} (X : D.Ext) : ℝ := min (D.γ₁ / 2) X.γ₀

theorem Ext.ρm_pos {D : TBData ι A} (X : D.Ext) : 0 < X.ρm :=
  lt_min (half_pos D.γ₁_pos) X.γ₀_pos

/-- The bound of `‖Ĥ_{q + w v}‖` in the strip. -/
noncomputable def Ext.CC {D : TBData ι A} (X : D.Ext) : ℝ :=
  Fintype.card A * D.CiC + Fintype.card ι * (Fintype.card A
    * (D.cs ^ 2 * X.Cc * Real.exp (X.γc * X.ρm) * sumK X.γc D.δr))

theorem Ext.CC_nonneg {D : TBData ι A} (X : D.Ext) : 0 ≤ X.CC := by
  unfold Ext.CC
  have := D.CiC_nonneg; have := X.Cc_nonneg; have := sumK_nonneg X.γc D.δr
  have := D.cs_nonneg
  positivity

/-- The hopping data at the complex momentum `q + w v`. -/
noncomputable def cHop (D : TBData ι A) (X : D.Ext) (v w : ℂ) : Hopping ι A where
  τ := D.τ
  c := fun t ↦ (D.cst t : ℂ)
  intra := D.intraC v w
  inter := fun s α t β ξ ↦ X.hhatE s α t β (ξ + (w.re : ℂ) * v) ((w.im : ℂ) * v)

variable [DecidableEq ι]

/-- For real `x` the continued entries are the entries of `Ĥ_{q + x v}`. -/
theorem cHop_entry_real (D : TBData ι A) (X : D.Ext) (v q : ℂ) (x : ℝ) (a b : Label ι A) :
    (D.cHop X v x).entry q a b = D.toRModel.entry (q + x * v) a b := by
  have hi : ∀ s α β p, (D.cHop X v x).intra s α β p = D.toRModel.intra s α β (p + x * v) :=
    fun s α β p ↦ D.intraC_real v x s α β p
  have he : ∀ s α t β ξ, (D.cHop X v x).inter s α t β ξ
      = D.toRModel.inter s α t β (ξ + x * v) := fun s α t β ξ ↦ by
    show X.hhatE s α t β (ξ + (((x : ℂ)).re : ℂ) * v) ((((x : ℂ)).im : ℂ) * v) = D.hhat s α t β _
    rw [ofReal_im, ofReal_zero, zero_mul, X.hhatE_zero, ofReal_re]
  have e1 : ∀ S : ℂ, q + S + x * v = q + x * v + S := fun S ↦ by ring
  have e2 : ∀ g S : ℂ, q + g + S + x * v = q + x * v + g + S := fun g S ↦ by ring
  unfold Hopping.entry
  rw [hi, he, e1, e2]
  rfl

/-- `Ĥ_{q + (w+1) v}` has the entries of `Ĥ_{(q + v) + w v}`. -/
theorem cHop_entry_add_one (D : TBData ι A) (X : D.Ext) (v q w : ℂ) (a b : Label ι A) :
    (D.cHop X v (w + 1)).entry q a b = (D.cHop X v w).entry (q + v) a b := by
  have hi : ∀ s α β p, (D.cHop X v (w + 1)).intra s α β p
      = (D.cHop X v w).intra s α β (p + v) := fun s α β p ↦ D.intraC_add_one v w s α β p
  have he : ∀ s α t β ξ, (D.cHop X v (w + 1)).inter s α t β ξ
      = (D.cHop X v w).inter s α t β (ξ + v) := fun s α t β ξ ↦ by
    show X.hhatE s α t β (ξ + (((w + 1).re : ℝ) : ℂ) * v) ((((w + 1).im : ℝ) : ℂ) * v)
      = X.hhatE s α t β (ξ + v + (w.re : ℂ) * v) ((w.im : ℂ) * v)
    rw [add_re, add_im, one_re, one_im, add_zero]
    congr 1
    push_cast; ring
  have e1 : ∀ S : ℂ, q + S + v = q + v + S := fun S ↦ by ring
  have e2 : ∀ g S : ℂ, q + g + S + v = q + v + g + S := fun g S ↦ by ring
  unfold Hopping.entry
  rw [hi, he, e1, e2]
  rfl

/-- The entries are holomorphic in `w` for `|Im w| ‖v‖ < ρ_m`. -/
theorem differentiableOn_cHop_entry (D : TBData ι A) (X : D.Ext) (v q : ℂ) (x y : Label ι A) :
    DifferentiableOn ℂ (fun w ↦ (D.cHop X v w).entry q x y) {w | |w.im| * ‖v‖ < X.ρm} := by
  classical
  have hU1 : {w : ℂ | |w.im| * ‖v‖ < X.ρm} ⊆ {w | |w.im| * ‖v‖ < D.γ₁ / 2} :=
    fun w (hw : |w.im| * ‖v‖ < X.ρm) ↦
      show |w.im| * ‖v‖ < D.γ₁ / 2 from lt_of_lt_of_le hw (min_le_left _ _)
  have hU2 : {w : ℂ | |w.im| * ‖v‖ < X.ρm} ⊆ {w | |w.im| * ‖v‖ < X.γ₀} :=
    fun w (hw : |w.im| * ‖v‖ < X.ρm) ↦
      show |w.im| * ‖v‖ < X.γ₀ from lt_of_lt_of_le hw (min_le_right _ _)
  unfold Hopping.entry
  by_cases hl : x.lay = y.lay
  · by_cases hG : x.G = y.G
    · simp only [hl, hG, ite_true]
      exact (D.differentiableOn_intraC v _ _ _ _).mono hU1
    · simp only [hl, hG, ite_true, ite_false]
      exact differentiableOn_const _
  · by_cases h3 : ∀ t, t ≠ x.lay → t ≠ y.lay → y.G t = x.G t
    · simp only [hl, ite_false, eq_true h3, ite_true]
      have h := ((X.hhatE_diff x.lay x.orb y.lay y.orb (q + y.G x.lay + ∑ t, x.G t) v).mono
        hU2).const_mul ((D.cst x.lay : ℂ) * (D.cst y.lay : ℂ)
          * cexp (I * ((dot (y.G x.lay) (D.τ x.lay x.orb) : ℂ)
            - (dot (x.G y.lay) (D.τ y.lay y.orb) : ℂ))))
      exact h
    · simp only [hl, eq_false h3, ite_false]
      exact differentiableOn_const _

/-- The interlayer part of the majorant of the entries near `w₀`. -/
noncomputable def Ext.Fmaj {D : TBData ι A} (X : D.Ext) (v w₀ : ℂ) (ξ : ℂ) : ℝ :=
  D.cs ^ 2 * X.Cc * Real.exp (X.γc * X.ρm) * Real.exp (-(X.γc * ‖ξ + (w₀.re : ℂ) * v‖))

theorem Ext.Fmaj_nonneg {D : TBData ι A} (X : D.Ext) (v w₀ ξ : ℂ) : 0 ≤ X.Fmaj v w₀ ξ := by
  unfold Ext.Fmaj
  have := X.Cc_nonneg
  positivity

theorem Ext.Fmaj_sum_le {D : TBData ι A} (X : D.Ext) (v w₀ : ℂ) (t : ι) (p : ℂ)
    (s : Finset (D.toRModel.Λ t)) :
    ∑ g ∈ s, X.Fmaj v w₀ (p + (g : ℂ))
      ≤ D.cs ^ 2 * X.Cc * Real.exp (X.γc * X.ρm) * sumK X.γc D.δr := by
  unfold Ext.Fmaj
  rw [← mul_sum]
  have hc := X.Cc_nonneg
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := discrete_sum_finset (fun g : D.toRModel.Λ t ↦ p + (g : ℂ) + (w₀.re : ℂ) * v)
    D.toRModel.δ_pos (fun g g' hne ↦ ?_) X.γc_pos s
  · exact h
  · have h1 : p + (g : ℂ) + (w₀.re : ℂ) * v - (p + (g' : ℂ) + (w₀.re : ℂ) * v)
        = ((g - g' : D.toRModel.Λ t) : ℂ) := by push_cast; ring
    rw [h1]
    exact D.toRModel.sep t _ (g - g').2 fun h ↦ hne (sub_eq_zero.mp (Subtype.ext h))

/-- The entries at `w` are bounded by the majorant at `w₀` if `|Re w - Re w₀| ‖v‖ ≤ ρ_m`. -/
theorem norm_cHop_entry_le (D : TBData ι A) (X : D.Ext) {v w : ℂ} (hw : |w.im| * ‖v‖ < X.ρm)
    {w₀ : ℂ} (hre : |w.re - w₀.re| * ‖v‖ ≤ X.ρm) (q : ℂ) (x y : Label ι A) :
    ‖(D.cHop X v w).entry q x y‖ ≤ majorant D.CiC (X.Fmaj v w₀) q x y := by
  refine (D.cHop X v w).norm_entry_le_majorant (X.Fmaj v w₀)
    (fun s α β p ↦ D.norm_intraC_le (le_of_lt (lt_of_lt_of_le hw (min_le_left _ _))) s α β p)
    (fun s α t β ξ ↦ ?_) q x y
  have hζ : ‖(w.im : ℂ) * v‖ < X.γ₀ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact lt_of_lt_of_le hw (min_le_right _ _)
  have h1 := X.hhatE_le s α t β (ξ + (w.re : ℂ) * v) _ hζ
  have h2 : ‖ξ + (w₀.re : ℂ) * v‖ ≤ ‖ξ + (w.re : ℂ) * v‖ + X.ρm := by
    have e : ξ + (w₀.re : ℂ) * v = (ξ + (w.re : ℂ) * v) + ((w₀.re - w.re : ℝ) : ℂ) * v := by
      push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact hre
  have h3 : Real.exp (-(X.γc * ‖ξ + (w.re : ℂ) * v‖))
      ≤ Real.exp (X.γc * X.ρm) * Real.exp (-(X.γc * ‖ξ + (w₀.re : ℂ) * v‖)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := X.γc_pos
    nlinarith
  have hc := X.Cc_nonneg
  calc ‖(D.cHop X v w).c s * (D.cHop X v w).c t * (D.cHop X v w).inter s α t β ξ‖
      ≤ D.cs ^ 2 * ‖X.hhatE s α t β (ξ + (w.re : ℂ) * v) ((w.im : ℂ) * v)‖ :=
        D.norm_c_mul_le s t _
    _ ≤ D.cs ^ 2 * (X.Cc * Real.exp (-(X.γc * ‖ξ + (w.re : ℂ) * v‖))) :=
        mul_le_mul_of_nonneg_left h1 (pow_two_nonneg _)
    _ ≤ D.cs ^ 2 * (X.Cc * (Real.exp (X.γc * X.ρm)
          * Real.exp (-(X.γc * ‖ξ + (w₀.re : ℂ) * v‖)))) := by gcongr
    _ = X.Fmaj v w₀ ξ := by unfold Ext.Fmaj; ring

section operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The continued operator `Ĥ_{q + w v}`**, `w ∈ ℂ`. -/
noncomputable def Tc (D : TBData ι A) (X : D.Ext) (b : HilbertBasis D.toRModel.Lab ℂ H)
    (v q w : ℂ) : H →L[ℂ] H :=
  opOfEntries b fun x y ↦ (D.cHop X v w).entry q x.1 y.1

omit [CompleteSpace H] in
/-- For real `x`, the continued operator is `Ĥ_{q + x v}`. -/
theorem Tc_real (D : TBData ι A) (X : D.Ext) (b : HilbertBasis D.toRModel.Lab ℂ H) (v q : ℂ)
    (x : ℝ) : D.Tc X b v q x = D.toRModel.Hhat b (q + x * v) := by
  unfold Tc RModel.Hhat
  congr 1
  funext a c
  exact D.cHop_entry_real X v q x a.1 c.1

theorem schurBound_majorant (D : TBData ι A) (X : D.Ext) (v w₀ q : ℂ) :
    (∀ (x : D.toRModel.Lab) (s : Finset D.toRModel.Lab),
        ∑ y ∈ s, majorant D.CiC (X.Fmaj v w₀) q x.1 y.1 ≤ X.CC)
      ∧ ∀ (y : D.toRModel.Lab) (s : Finset D.toRModel.Lab),
        ∑ x ∈ s, majorant D.CiC (X.Fmaj v w₀) q x.1 y.1 ≤ X.CC :=
  ⟨fun x s ↦ majorant_row_le D.toRModel.Λ (X.Fmaj v w₀) D.CiC_nonneg (X.Fmaj_nonneg v w₀)
      (X.Fmaj_sum_le v w₀) q x s,
    fun y s ↦ majorant_col_le D.toRModel.Λ (X.Fmaj v w₀) D.CiC_nonneg (X.Fmaj_nonneg v w₀)
      (X.Fmaj_sum_le v w₀) q y s⟩

/-- The absolute row and column sums of the continued matrix are at most `X.CC`. -/
theorem schurBound_cHop (D : TBData ι A) (X : D.Ext) {v w : ℂ} (hw : |w.im| * ‖v‖ < X.ρm)
    (q : ℂ) : SchurBound (fun x y : D.toRModel.Lab ↦ (D.cHop X v w).entry q x.1 y.1) X.CC := by
  have hm := D.schurBound_majorant X v w q
  have hle : ∀ x y : D.toRModel.Lab, ‖(D.cHop X v w).entry q x.1 y.1‖
      ≤ majorant D.CiC (X.Fmaj v w) q x.1 y.1 := fun x y ↦
    D.norm_cHop_entry_le X hw (by simp [X.ρm_pos.le]) q x.1 y.1
  exact ⟨fun x s ↦ (Finset.sum_le_sum fun y _ ↦ hle x y).trans (hm.1 x s),
    fun y s ↦ (Finset.sum_le_sum fun x _ ↦ hle x y).trans (hm.2 y s)⟩

omit [CompleteSpace H] in
theorem Tc_entry (D : TBData ι A) (X : D.Ext) (b : HilbertBasis D.toRModel.Lab ℂ H) {v w : ℂ}
    (hw : |w.im| * ‖v‖ < X.ρm) (q : ℂ) (x y : D.toRModel.Lab) :
    inner ℂ (b x) (D.Tc X b v q w (b y)) = (D.cHop X v w).entry q x.1 y.1 :=
  opOfEntries_entry b X.CC_nonneg (D.schurBound_cHop X hw q) x y

/-- **`w ↦ Ĥ_{q + w v}` is holomorphic in the operator norm and bounded by `X.CC` for
`|Im w| < ρ_m/‖v‖`, and self-adjoint for real `w`.** -/
theorem stripFamily_Tc (D : TBData ι A) (X : D.Ext) (b : HilbertBasis D.toRModel.Lab ℂ H)
    {v : ℂ} (hv : v ≠ 0) (q : ℂ) : StripFamily (D.Tc X b v q) (X.ρm / ‖v‖) X.CC := by
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hstrip : ∀ w : ℂ, |w.im| < X.ρm / ‖v‖ → |w.im| * ‖v‖ < X.ρm := fun w hw ↦
    (lt_div_iff₀ hv0).mp hw
  refine ⟨fun w₀ hw₀ ↦ ?_, fun w hw ↦
    norm_opOfEntries_le b X.CC_nonneg (D.schurBound_cHop X (hstrip w hw) q), fun x ↦ ?_⟩
  · have hw₀' : |w₀.im| < X.ρm / ‖v‖ := hw₀
    obtain ⟨r, hr⟩ : ∃ r, r = X.ρm / ‖v‖ - |w₀.im| := ⟨_, rfl⟩
    have hr0 : 0 < r := by rw [hr]; linarith
    have hball : ∀ w ∈ Metric.ball w₀ r,
        |w.im| * ‖v‖ < X.ρm ∧ |w.re - w₀.re| * ‖v‖ ≤ X.ρm := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have h1 : |w.im - w₀.im| ≤ ‖w - w₀‖ := by
        rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
      have h2 : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
        rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
      have h3 : |w.im| ≤ |w.im - w₀.im| + |w₀.im| := by
        have := abs_add_le (w.im - w₀.im) w₀.im
        simpa using this
      have h4 : |w.im| < X.ρm / ‖v‖ := by rw [hr] at hw; linarith
      refine ⟨hstrip w h4, ?_⟩
      have h5 : |w.re - w₀.re| ≤ X.ρm / ‖v‖ := by
        rw [hr] at hw; linarith [abs_nonneg w₀.im]
      calc |w.re - w₀.re| * ‖v‖ ≤ X.ρm / ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right h5 hv0.le
        _ = X.ρm := div_mul_cancel₀ _ hv0.ne'
    have hm := D.schurBound_majorant X v w₀ q
    have := hasDerivAt_opOfEntries b
      (fun w (x y : D.toRModel.Lab) ↦ (D.cHop X v w).entry q x.1 y.1)
      (fun x y ↦ majorant D.CiC (X.Fmaj v w₀) q x.1 y.1) hr0 w₀ X.CC_nonneg
      (fun x y ↦ (D.differentiableOn_cHop_entry X v q x.1 y.1).mono fun w hw ↦ (hball w hw).1)
      (fun w hw x y ↦ D.norm_cHop_entry_le X (hball w hw).1 (hball w hw).2 q x.1 y.1) hm.1 hm.2
    exact this.differentiableAt.differentiableWithinAt
  · rw [D.Tc_real]
    exact D.toRModel.isSelfAdjoint_Hhat b _

/-- **Periodicity of the continued operator (Lemma S2.1 at complex momenta).** For
`v ∈ ℛ_j^*`: `Ĥ_{q + (w+1) v} = V⋆ Ĥ_{q + w v} V`, where the unitary `V` maps the basis vector
of the zero label `(0, jα)` to a multiple of itself. -/
theorem exists_unitary_Tc (D : TBData ι A) (X : D.Ext) (b : HilbertBasis D.toRModel.Lab ℂ H)
    (j : ι) (α : A) (m : ℤ × ℤ) (q : ℂ) {w : ℂ}
    (hw : |w.im| * ‖pt (D.b₁ j) (D.b₂ j) m‖ < X.ρm) :
    ∃ V : H →L[ℂ] H, V ∈ unitary (H →L[ℂ] H)
      ∧ (∃ c : ℂ, ‖c‖ = 1
        ∧ V (b (D.toRModel.zeroLab j α)) = c • b (D.toRModel.zeroLab j α))
      ∧ star V * D.Tc X b (pt (D.b₁ j) (D.b₂ j) m) q w * V
        = D.Tc X b (pt (D.b₁ j) (D.b₂ j) m) q (w + 1) := by
  classical
  obtain ⟨g, hgdef⟩ : ∃ g : ι → ℂ, g = fun t ↦ if t = j then pt (D.b₁ j) (D.b₂ j) m else 0 :=
    ⟨_, rfl⟩
  have hg : ∀ t, g t ∈ D.toRModel.Λ t := fun t ↦ by
    by_cases ht : t = j
    · subst ht
      simp only [hgdef, ite_true]
      exact ⟨m, rfl⟩
    · simp only [hgdef, ht, ite_false]; exact zero_mem _
  have hsum : ∑ t, g t = pt (D.b₁ j) (D.b₂ j) m := by simp [hgdef]
  have hfix : D.toRModel.shiftLab g hg (D.toRModel.zeroLab j α) = D.toRModel.zeroLab j α := by
    refine Subtype.ext (Label.ext' rfl (funext fun t ↦ ?_) rfl)
    by_cases ht : t = j
    · simp [RModel.zeroLab, Label.shift, ht]
    · simp [RModel.zeroLab, Label.shift, ht, hgdef]
  obtain ⟨V, hVu, hV⟩ := exists_unitary_of_perm b (D.toRModel.shiftLab g hg)
    (D.toRModel.phase g) (D.toRModel.norm_phase g)
  have hw1 : |(w + 1).im| * ‖pt (D.b₁ j) (D.b₂ j) m‖ < X.ρm := by simpa using hw
  refine ⟨V, hVu, ⟨D.toRModel.phase g (D.toRModel.zeroLab j α), D.toRModel.norm_phase g _, ?_⟩,
    ?_⟩
  · have := hV (D.toRModel.zeroLab j α)
    rwa [hfix] at this
  · refine conj_eq_of_entries b (D.toRModel.shiftLab g hg) (D.toRModel.phase g)
      (D.toRModel.norm_phase g) hV fun x y ↦ ?_
    have hper : ∀ s α β p, (D.cHop X (pt (D.b₁ j) (D.b₂ j) m) w).intra s α β (p - g s)
        = exp (I * dot (g s) ((D.cHop X (pt (D.b₁ j) (D.b₂ j) m) w).τ s α
            - (D.cHop X (pt (D.b₁ j) (D.b₂ j) m) w).τ s β))
          * (D.cHop X (pt (D.b₁ j) (D.b₂ j) m) w).intra s α β p := by
      intro s α β p
      show D.intraC _ w s α β (p - g s)
        = exp (I * dot (g s) (D.τ s α - D.τ s β)) * D.intraC _ w s α β p
      by_cases hs : s = j
      · subst hs
        simp only [hgdef, ite_true]
        exact D.intraC_qp _ w s α β p m
      · simp only [hgdef, hs, ite_false, sub_zero]
        simp [dot]
    rw [D.Tc_entry X b hw, D.Tc_entry X b hw1, RModel.shiftLab_coe, RModel.shiftLab_coe,
      entry_shift (D.cHop X (pt (D.b₁ j) (D.b₂ j) m) w) g q x.1 y.1 hper, hsum,
      D.cHop_entry_add_one]
    have hτ : (D.cHop X (pt (D.b₁ j) (D.b₂ j) m) w).τ = D.toRModel.τ := rfl
    rw [hτ]
    unfold RModel.phase
    congr 2
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]

/-- **Lemma S2.7 and Corollaries S2.1, S2.2 for `δ_ε`.** For `v ∈ ℛ_j^*`, `v ≠ 0`, the function
`x ↦ [δ_ε(E - Ĥ_{q + x v})]_{(0,jα)}^{(0,jα)}` is the restriction to the real axis of a
function that is `1`-periodic, continuous for `|Im w| ≤ ρ_g`, holomorphic in the interior and
bounded by `2 e^{1/2}/(ε √(2π))`, for every `ρ_g < ρ_m/(2‖v‖)` with
`(2 X.CC ‖v‖/ρ_m) ρ_g ≤ ε`. -/
theorem stripPeriodic_diag (D : TBData ι A) (X : D.Ext) (b : HilbertBasis D.toRModel.Lab ℂ H)
    (j : ι) (α : A) (m : ℤ × ℤ) (hm : pt (D.b₁ j) (D.b₂ j) m ≠ 0) (q : ℂ) {ε : ℝ} (hε : 0 < ε)
    (E : ℝ) {ρg : ℝ} (hρg : ρg < X.ρm / ‖pt (D.b₁ j) (D.b₂ j) m‖ / 2)
    (hρε : 2 * X.CC / (X.ρm / ‖pt (D.b₁ j) (D.b₂ j) m‖) * ρg ≤ ε) :
    ∃ g : ℂ → ℂ, StripPeriodic g ρg (2 * Real.exp (1 / 2) / (ε * √(2 * Real.pi)))
      ∧ ∀ x : ℝ, g x = inner ℂ (b (D.toRModel.zeroLab j α))
          (cfc (fun x : ℝ ↦ gauss ε (E - x))
            (D.toRModel.Hhat b (q + x * pt (D.b₁ j) (D.b₂ j) m)) (b (D.toRModel.zeroLab j α))) := by
  have hv0 : 0 < ‖pt (D.b₁ j) (D.b₂ j) m‖ := norm_pos_iff.mpr hm
  have hF := D.stripFamily_Tc X b hm q
  refine ⟨fun w ↦ gaussEntry ε E (D.Tc X b (pt (D.b₁ j) (D.b₂ j) m) q w)
      (b (D.toRModel.zeroLab j α)) (b (D.toRModel.zeroLab j α)),
    hF.stripPeriodic_gaussEntry (div_pos X.ρm_pos hv0) hε E hρg hρε
      (b.orthonormal.norm_eq_one _) (fun w hw ↦ ?_), fun x ↦ ?_⟩
  · exact D.exists_unitary_Tc X b j α m q ((lt_div_iff₀ hv0).mp hw)
  · beta_reduce
    rw [gaussEntry_eq_cfc (hF.sa x) hε E, D.Tc_real]

end operator

end TBData

end DosProofs
