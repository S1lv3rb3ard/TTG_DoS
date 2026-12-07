import DosProofs.RealSpace
import DosProofs.Averaging
import DosProofs.Assembly
import DosProofs.Continuity
set_option linter.deprecated false
set_option linter.unusedSectionVars false

/-!
# Theorem 2.14: `Tr f(H) = 𝒯 f(Ĥ)`

* `colv`: the columns `x ↦ [Hⁿ]_{x,x₀}` of the powers of `H`; they are absolutely summable and
  `colv (n+1) = H colv n`.
* `hcol`: the entries of the powers of `Ĥ_q`; `hcol_row`: their absolute row sums are at most
  `M.CHⁿ`.
* `hasSum_Wq_colv`: `W_q(Hⁿ e_{x₀}) = Ĥ_qⁿ W_q(e_{x₀})` (equation (S2.x) of Step 1).
* `inversion`: Fourier inversion over the cell `Γ_j^*`.
-/

namespace DosProofs

open Complex ComplexConjugate MeasureTheory Filter Topology Finset

namespace TBData

variable {ι A : Type*} [DecidableEq ι] [Fintype ι] [Fintype A] [DecidableEq A]

/-! ### The columns of the powers of `H` -/

/-- `H` maps absolutely summable vectors to absolutely summable vectors. -/
theorem summable_Hmat (D : TBData ι A) (R : D.RealData) {ψ : Site ι A → ℂ}
    (hψ : Summable fun x ↦ ‖ψ x‖) : Summable fun x ↦ ‖D.Hmat R ψ x‖ := by
  refine summable_of_sum_le (c := D.CR R * ∑' y, ‖ψ y‖) (fun _ ↦ norm_nonneg _) fun s ↦ ?_
  have hs : ∀ x, Summable fun y ↦ ‖D.realEntry R x y‖ * ‖ψ y‖ := fun x ↦ by
    simpa [norm_mul] using D.norm_Hmat_le R hψ x
  have hmaj : Summable fun y ↦ D.CR R * ‖ψ y‖ := hψ.mul_left _
  have hle : ∀ y, (∑ x ∈ s, ‖D.realEntry R x y‖) * ‖ψ y‖ ≤ D.CR R * ‖ψ y‖ := fun y ↦
    mul_le_mul_of_nonneg_right (D.realEntry_col_le R y s) (norm_nonneg _)
  calc ∑ x ∈ s, ‖D.Hmat R ψ x‖ ≤ ∑ x ∈ s, ∑' y, ‖D.realEntry R x y‖ * ‖ψ y‖ := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        unfold Hmat
        refine (norm_tsum_le_tsum_norm (D.norm_Hmat_le R hψ x)).trans (le_of_eq ?_)
        simp_rw [norm_mul]
    _ = ∑' y, (∑ x ∈ s, ‖D.realEntry R x y‖) * ‖ψ y‖ := by
        rw [← Summable.tsum_finsetSum fun x _ ↦ hs x]
        congr 1; funext y; rw [Finset.sum_mul]
    _ ≤ ∑' y, D.CR R * ‖ψ y‖ :=
        Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun y ↦ mul_nonneg
          (sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)) hle hmaj) hmaj
    _ = _ := tsum_mul_left

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The column `x ↦ [Hⁿ]_{x,x₀}` of the power `Hⁿ`. -/
noncomputable def colv (D : TBData ι A) (R : D.RealData) (b : HilbertBasis (Site ι A) ℂ H)
    (x₀ : Site ι A) (n : ℕ) (x : Site ι A) : ℂ :=
  inner ℂ (b x) ((D.Hreal R b ^ n) (b x₀))

theorem colv_zero (D : TBData ι A) (R : D.RealData) (b : HilbertBasis (Site ι A) ℂ H)
    (x₀ x : Site ι A) : D.colv R b x₀ 0 x = if x = x₀ then 1 else 0 := by
  unfold colv
  rw [pow_zero, ContinuousLinearMap.one_apply]
  exact (orthonormal_iff_ite.mp b.orthonormal) x x₀

theorem colv_succ (D : TBData ι A) (R : D.RealData) (b : HilbertBasis (Site ι A) ℂ H)
    (x₀ : Site ι A) (n : ℕ) : D.colv R b x₀ (n + 1) = D.Hmat R (D.colv R b x₀ n) := by
  funext x
  unfold colv Hmat
  rw [pow_succ', ← (entry_mul b (D.Hreal R b) (D.Hreal R b ^ n) x x₀).tsum_eq]
  simp_rw [D.Hreal_entry R b]

theorem summable_colv (D : TBData ι A) (R : D.RealData) (b : HilbertBasis (Site ι A) ℂ H)
    (x₀ : Site ι A) (n : ℕ) : Summable fun x ↦ ‖D.colv R b x₀ n x‖ := by
  induction n with
  | zero =>
    refine summable_of_ne_finset_zero (s := {x₀}) fun x hx ↦ ?_
    rw [D.colv_zero R b, if_neg (by simpa using hx), norm_zero]
  | succ n ih =>
    rw [D.colv_succ R b]
    exact D.summable_Hmat R ih

/-- The Bloch transform of the coordinate vector `e_{x₀}`. -/
theorem bloch_colv_zero (D : TBData ι A) (R : D.RealData) (b : HilbertBasis (Site ι A) ℂ H)
    (x₀ : Site ι A) (k : ι) (β : A) (p : ℂ) :
    D.bloch (D.colv R b x₀ 0) k β p
      = if k = x₀.1 ∧ β = x₀.2.2 then exp (-(I * (dot p (D.pos x₀) : ℝ))) else 0 := by
  obtain ⟨j, n₀, α⟩ := x₀
  unfold bloch
  simp_rw [D.colv_zero R b]
  by_cases h : k = j ∧ β = α
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl⟩, tsum_eq_single n₀ fun n hn ↦ by simp [hn]]
    simp
  · rw [if_neg h]
    refine (tsum_congr fun n ↦ ?_).trans tsum_zero
    rw [if_neg fun he ↦ h ?_, mul_zero]
    simp only [Prod.mk.injEq] at he
    exact ⟨he.1, he.2.2⟩

/-! ### The powers of `Ĥ_q` -/

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- The entries `[Ĥ_qⁿ]_{x,z}`. -/
noncomputable def hcol (D : TBData ι A) (b' : HilbertBasis D.toRModel.Lab ℂ H') (q : ℂ) (n : ℕ)
    (x z : D.toRModel.Lab) : ℂ :=
  inner ℂ (b' x) ((D.toRModel.Hhat b' q ^ n) (b' z))

theorem hcol_succ (D : TBData ι A) (b' : HilbertBasis D.toRModel.Lab ℂ H') (q : ℂ) (n : ℕ)
    (x z : D.toRModel.Lab) :
    HasSum (fun y ↦ D.toRModel.entry q x.1 y.1 * D.hcol b' q n y z) (D.hcol b' q (n + 1) x z) := by
  unfold hcol
  rw [pow_succ']
  have h := entry_mul b' (D.toRModel.Hhat b' q) (D.toRModel.Hhat b' q ^ n) x z
  simp_rw [D.toRModel.Hhat_entry b' q] at h
  exact h

theorem summable_entry (D : TBData ι A) (q : ℂ) (x : D.toRModel.Lab) :
    Summable fun y : D.toRModel.Lab ↦ ‖D.toRModel.entry q x.1 y.1‖ :=
  (D.toRModel.schurBound q).summable_row x

theorem tsum_entry_le (D : TBData ι A) (q : ℂ) (x : D.toRModel.Lab) :
    ∑' y : D.toRModel.Lab, ‖D.toRModel.entry q x.1 y.1‖ ≤ D.toRModel.CH :=
  (D.summable_entry q x).tsum_le_of_sum_le fun s ↦ D.toRModel.row_le q x s

/-- The absolute row sums of `Ĥ_qⁿ` are at most `M.CHⁿ`. -/
theorem hcol_row (D : TBData ι A) (b' : HilbertBasis D.toRModel.Lab ℂ H') (q : ℂ) (n : ℕ)
    (x : D.toRModel.Lab) :
    Summable (fun z ↦ ‖D.hcol b' q n x z‖) ∧ ∑' z, ‖D.hcol b' q n x z‖ ≤ D.toRModel.CH ^ n := by
  classical
  induction n generalizing x with
  | zero =>
    have e : ∀ z, ‖D.hcol b' q 0 x z‖ = if z = x then 1 else 0 := fun z ↦ by
      unfold hcol
      rw [pow_zero, ContinuousLinearMap.one_apply,
        (orthonormal_iff_ite.mp b'.orthonormal) x z]
      by_cases h : z = x
      · rw [if_pos h.symm, if_pos h, norm_one]
      · rw [if_neg (Ne.symm h), if_neg h, norm_zero]
    simp_rw [e]
    exact ⟨(hasSum_ite_eq x (1 : ℝ)).summable, by rw [tsum_ite_eq, pow_zero]⟩
  | succ n ih =>
    have hCH := D.toRModel.CH_nonneg
    have hb : ∀ y z, ‖D.hcol b' q n y z‖ ≤ D.toRModel.CH ^ n := fun y z ↦
      ((ih y).1.le_tsum z fun _ _ ↦ norm_nonneg _).trans (ih y).2
    have hs : ∀ z, Summable fun y : D.toRModel.Lab ↦ ‖D.toRModel.entry q x.1 y.1‖ * ‖D.hcol b' q n y z‖ :=
      fun z ↦ Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (fun y ↦ mul_le_mul_of_nonneg_left (hb y z) (norm_nonneg _))
        ((D.summable_entry q x).mul_right _)
    have hT : ∀ s : Finset D.toRModel.Lab,
        ∑ z ∈ s, ‖D.hcol b' q (n + 1) x z‖ ≤ D.toRModel.CH ^ (n + 1) := fun s ↦ by
      have hmaj : Summable fun y : D.toRModel.Lab ↦ ‖D.toRModel.entry q x.1 y.1‖ * D.toRModel.CH ^ n :=
        (D.summable_entry q x).mul_right _
      have hle : ∀ y : D.toRModel.Lab, ∑ z ∈ s, ‖D.toRModel.entry q x.1 y.1‖ * ‖D.hcol b' q n y z‖
          ≤ ‖D.toRModel.entry q x.1 y.1‖ * D.toRModel.CH ^ n := fun y ↦ by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact ((ih y).1.sum_le_tsum s fun _ _ ↦ norm_nonneg _).trans (ih y).2
      calc ∑ z ∈ s, ‖D.hcol b' q (n + 1) x z‖
          ≤ ∑ z ∈ s, ∑' y : D.toRModel.Lab, ‖D.toRModel.entry q x.1 y.1‖ * ‖D.hcol b' q n y z‖ := by
            refine Finset.sum_le_sum fun z _ ↦ ?_
            rw [← (D.hcol_succ b' q n x z).tsum_eq]
            refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
            · simpa [norm_mul] using hs z
            · simp_rw [norm_mul]
        _ = ∑' y : D.toRModel.Lab, ∑ z ∈ s, ‖D.toRModel.entry q x.1 y.1‖ * ‖D.hcol b' q n y z‖ :=
            (Summable.tsum_finsetSum fun z _ ↦ hs z).symm
        _ ≤ ∑' y : D.toRModel.Lab, ‖D.toRModel.entry q x.1 y.1‖ * D.toRModel.CH ^ n :=
            Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun (y : D.toRModel.Lab) ↦ sum_nonneg fun _ _ ↦
              mul_nonneg (norm_nonneg _) (norm_nonneg _)) hle hmaj) hmaj
        _ ≤ D.toRModel.CH * D.toRModel.CH ^ n := by
            rw [tsum_mul_right]
            exact mul_le_mul_of_nonneg_right (D.tsum_entry_le q x) (pow_nonneg hCH _)
        _ = _ := by rw [pow_succ']
    have hsum := summable_of_sum_le (fun _ ↦ norm_nonneg _) hT
    exact ⟨hsum, hsum.tsum_le_of_sum_le hT⟩


/-! ### Step 1: `W_q(Hⁿ e_{x₀}) = Ĥ_qⁿ W_q(e_{x₀})` -/

/-- `∑_t (c_t^*)⁻¹`, a bound of the entries of `W_q e_{x₀}`. -/
noncomputable def Wb (D : TBData ι A) : ℝ := ∑ t, (D.cst t)⁻¹

theorem Wb_nonneg (D : TBData ι A) : 0 ≤ D.Wb :=
  sum_nonneg fun t _ ↦ inv_nonneg.mpr (D.cst_nonneg t)

theorem norm_Wq_colv_zero_le (D : TBData ι A) (R : D.RealData) (b : HilbertBasis (Site ι A) ℂ H)
    (x₀ : Site ι A) (q : ℂ) (z : D.toRModel.Lab) : ‖D.Wq q (D.colv R b x₀ 0) z‖ ≤ D.Wb := by
  unfold Wq
  rw [D.bloch_colv_zero R b, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (D.cst_nonneg _)]
  have h1 : ∀ (c : Prop) [Decidable c] (u : ℝ), ‖(if c then exp (-(I * (u : ℂ))) else 0)‖ ≤ 1 := by
    intro c _ u
    split_ifs
    · rw [norm_exp_neg_I_mul]
    · rw [norm_zero]; exact zero_le_one
  refine (mul_le_mul_of_nonneg_left (h1 _ _) (inv_nonneg.mpr (D.cst_nonneg _))).trans ?_
  rw [mul_one]
  exact single_le_sum (f := fun t ↦ (D.cst t)⁻¹) (fun t _ ↦ inv_nonneg.mpr (D.cst_nonneg t))
    (mem_univ _)

/-- **Step 1 of the proof of Theorem 2.14** (equation (S2.x)): for every label `x`,
`[W_q(Hⁿ e_{x₀})]_x = ∑_z [Ĥ_qⁿ]_{x,z} [W_q e_{x₀}]_z`. -/
theorem hasSum_Wq_colv (D : TBData ι A) (R : D.RealData) (b : HilbertBasis (Site ι A) ℂ H)
    (b' : HilbertBasis D.toRModel.Lab ℂ H') (x₀ : Site ι A) (q : ℂ) (n : ℕ)
    (x : D.toRModel.Lab) :
    HasSum (fun z ↦ D.hcol b' q n x z * D.Wq q (D.colv R b x₀ 0) z)
      (D.Wq q (D.colv R b x₀ n) x) := by
  classical
  induction n generalizing x with
  | zero =>
    have e : ∀ z, D.hcol b' q 0 x z * D.Wq q (D.colv R b x₀ 0) z
        = if z = x then D.Wq q (D.colv R b x₀ 0) x else 0 := fun z ↦ by
      unfold hcol
      rw [pow_zero, ContinuousLinearMap.one_apply,
        (orthonormal_iff_ite.mp b'.orthonormal) x z]
      by_cases h : z = x
      · rw [if_pos h.symm, if_pos h, one_mul, h]
      · rw [if_neg (Ne.symm h), if_neg h, zero_mul]
    simp_rw [e]
    exact hasSum_ite_eq x _
  | succ n ih =>
    have hw := D.norm_Wq_colv_zero_le R b x₀ q
    have hWb := D.Wb_nonneg
    have hCH := D.toRModel.CH_nonneg
    have hs1 : Summable fun z ↦ D.hcol b' q (n + 1) x z * D.Wq q (D.colv R b x₀ 0) z :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun z ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hw z) (norm_nonneg _))
        ((D.hcol_row b' q (n + 1) x).1.mul_right D.Wb))
    refine hs1.hasSum_iff.mpr ?_
    rw [D.colv_succ R b, ← (D.hasSum_Wq_Hmat R (D.summable_colv R b x₀ n) q x).tsum_eq]
    have hy : ∀ y, D.Wq q (D.colv R b x₀ n) y
        = ∑' z, D.hcol b' q n y z * D.Wq q (D.colv R b x₀ 0) z := fun y ↦ (ih y).tsum_eq.symm
    rw [tsum_congr fun y ↦ congrArg _ (hy y)]
    have hG : Summable fun c : D.toRModel.Lab × D.toRModel.Lab ↦
        ‖D.toRModel.entry q x.1 c.1.1‖ * (‖D.hcol b' q n c.1 c.2‖ * D.Wb) := by
      refine (summable_prod_of_nonneg fun c ↦ mul_nonneg (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) hWb)).mpr ⟨fun y ↦ ?_, ?_⟩
      · dsimp only
        exact ((D.hcol_row b' q n y).1.mul_right D.Wb).mul_left _
      · refine Summable.of_nonneg_of_le (fun y ↦ tsum_nonneg fun z ↦ mul_nonneg (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) hWb)) (fun y ↦ ?_)
          ((D.summable_entry q x).mul_right (D.toRModel.CH ^ n * D.Wb))
        dsimp only
        rw [tsum_mul_left, tsum_mul_right]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (D.hcol_row b' q n y).2 hWb) (norm_nonneg _)
    have hF : Summable (Function.uncurry fun (y z : D.toRModel.Lab) ↦
        D.toRModel.entry q x.1 y.1 * (D.hcol b' q n y z * D.Wq q (D.colv R b x₀ 0) z)) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun c ↦ ?_) hG)
      simp only [Function.uncurry, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hw c.2) (norm_nonneg _))
        (norm_nonneg _)
    have e1 : ∀ y : D.toRModel.Lab, D.toRModel.entry q x.1 y.1
        * ∑' z, D.hcol b' q n y z * D.Wq q (D.colv R b x₀ 0) z
        = ∑' z, D.toRModel.entry q x.1 y.1 * (D.hcol b' q n y z * D.Wq q (D.colv R b x₀ 0) z) :=
      fun y ↦ by rw [← tsum_mul_left]
    rw [tsum_congr e1, ← hF.tsum_comm]
    refine tsum_congr fun z ↦ ?_
    rw [← (D.hcol_succ b' q n x z).tsum_eq, ← tsum_mul_right]
    refine tsum_congr fun y ↦ ?_
    ring

/-! ### Fourier inversion over the cell -/

theorem dot_ofReal_mul_left' (x : ℝ) (v z : ℂ) : dot ((x : ℂ) * v) z = x * dot v z := by
  simp [dot]; ring

theorem cell_subset_ball (b₁ b₂ : ℂ) : cell b₁ b₂ ⊆ Metric.closedBall 0 (‖b₁‖ + ‖b₂‖) := by
  rintro _ ⟨p, ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h1,
    Real.norm_of_nonneg h2]
  have := mul_le_mul_of_nonneg_right h1'.le (norm_nonneg b₁)
  have := mul_le_mul_of_nonneg_right h2'.le (norm_nonneg b₂)
  linarith

theorem volume_cell_lt_top (b₁ b₂ : ℂ) : volume (cell b₁ b₂) < ⊤ :=
  (measure_mono (cell_subset_ball b₁ b₂)).trans_lt measure_closedBall_lt_top

theorem integrableOn_cell {F : ℂ → ℂ} (hF : Continuous F) (b₁ b₂ : ℂ) :
    IntegrableOn F (cell b₁ b₂) :=
  (hF.continuousOn.integrableOn_compact (isCompact_closedBall 0 _)).mono_set
    (cell_subset_ball b₁ b₂)

theorem integral_exp_int (k : ℤ) :
    ∫ x in (0 : ℝ)..1, exp (2 * Real.pi * I * k * x) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [if_neg hk]
    have hc : (2 * Real.pi * I * k : ℂ) ≠ 0 := by
      simp [hk, Real.pi_ne_zero, I_ne_zero]
    rw [integral_exp_mul_complex hc]
    have h1 : exp (2 * Real.pi * I * k * ((1 : ℝ) : ℂ)) = 1 := by
      rw [ofReal_one, mul_one]
      convert Complex.exp_int_mul_two_pi_mul_I k using 2
      ring
    rw [h1, ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

/-- `∫_{Γ_j^*} e^{iq·R} dq = |Γ_j^*| δ_{R,0}` for `R ∈ ℛ_j`. -/
theorem integral_cell_char (D : TBData ι A) (j : ι) (m : ℤ × ℤ) :
    ∫ q in cell (D.b₁ j) (D.b₂ j), exp (I * (dot q (pt (D.a₁ j) (D.a₂ j) m) : ℝ))
      = if m = 0 then (D.recipVol j : ℂ) else 0 := by
  have hc : Continuous fun q : ℂ ↦ exp (I * (dot q (pt (D.a₁ j) (D.a₂ j) m) : ℝ)) := by
    unfold dot; fun_prop
  rw [integral_cell (D.hB j) hc]
  have e : ∀ x₁ x₂ : ℝ,
      exp (I * (dot ((x₁ : ℂ) * D.b₁ j + (x₂ : ℂ) * D.b₂ j) (pt (D.a₁ j) (D.a₂ j) m) : ℝ))
        = exp (2 * Real.pi * I * m.1 * x₁) * exp (2 * Real.pi * I * m.2 * x₂) := by
    intro x₁ x₂
    rw [dot_add_left, dot_ofReal_mul_left', dot_ofReal_mul_left', dot_pt, dot_pt, D.dual₁₁,
      D.dual₁₂, D.dual₂₁, D.dual₂₂, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [e, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    integral_exp_int]
  rw [Complex.real_smul]
  unfold recipVol
  by_cases h1 : m.1 = 0 <;> by_cases h2 : m.2 = 0 <;> simp [h1, h2, Prod.ext_iff]

/-- **Fourier inversion over the cell.** For an absolutely summable vector `ψ`,
`ψ_{(R,jα)} = |Γ_j^*|⁻¹ ∫_{Γ_j^*} e^{iq·(R+τ_{jα})} [𝒢_j ψ]_α(q) dq`. -/
theorem inversion (D : TBData ι A) {ψ : Site ι A → ℂ} (hψ : Summable fun x ↦ ‖ψ x‖) (j : ι)
    (n₀ : ℤ × ℤ) (α : A) :
    ψ (j, n₀, α) = ((D.recipVol j : ℂ))⁻¹ * ∫ q in cell (D.b₁ j) (D.b₂ j),
      exp (I * (dot q (D.pos (j, n₀, α)) : ℝ)) * D.bloch ψ j α q := by
  have hV : (D.recipVol j : ℂ) ≠ 0 := by exact_mod_cast (abs_pos.mpr (D.hB j)).ne'
  set F : ℤ × ℤ → ℂ → ℂ := fun n q ↦
    exp (I * (dot q (pt (D.a₁ j) (D.a₂ j) (n₀ - n)) : ℝ)) * ψ (j, n, α) with hFdef
  have hF : ∀ q, exp (I * (dot q (D.pos (j, n₀, α)) : ℝ)) * D.bloch ψ j α q = ∑' n, F n q := by
    intro q
    unfold bloch
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [hFdef]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [pos]
    rw [pt_sub, dot_add_right, dot_add_right, dot_sub_right]
    push_cast
    ring
  simp_rw [hF]
  have hcF : ∀ n, Continuous (F n) := fun n ↦ by
    simp only [hFdef]; unfold dot; fun_prop
  have hint : ∀ n, Integrable (F n) (volume.restrict (cell (D.b₁ j) (D.b₂ j))) :=
    fun n ↦ integrableOn_cell (hcF n) _ _
  have hnorm : ∀ n, ∫ q in cell (D.b₁ j) (D.b₂ j), ‖F n q‖
      = volume.real (cell (D.b₁ j) (D.b₂ j)) * ‖ψ (j, n, α)‖ := fun n ↦ by
    simp only [hFdef, norm_mul, norm_exp_I_mul, one_mul]
    rw [setIntegral_const, smul_eq_mul]
  have hsum : Summable fun n ↦ ∫ q in cell (D.b₁ j) (D.b₂ j), ‖F n q‖ := by
    simp_rw [hnorm]
    exact (summable_slice hψ j α).mul_left _
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  have hn : ∀ n, ∫ q in cell (D.b₁ j) (D.b₂ j), F n q
      = (if n₀ - n = 0 then (D.recipVol j : ℂ) else 0) * ψ (j, n, α) := fun n ↦ by
    simp only [hFdef]
    rw [integral_mul_const, D.integral_cell_char j]
  simp_rw [hn]
  rw [tsum_eq_single n₀ fun n hn ↦ by rw [if_neg (sub_ne_zero.mpr (Ne.symm hn)), zero_mul],
    sub_self, if_pos rfl, ← mul_assoc, inv_mul_cancel₀ hV, one_mul]


/-! ### Equation (S2.x) and the average over one layer (Step 2) -/

theorem continuous_bloch (D : TBData ι A) {ψ : Site ι A → ℂ} (hψ : Summable fun x ↦ ‖ψ x‖)
    (k : ι) (β : A) : Continuous (D.bloch ψ k β) := by
  unfold bloch
  refine continuous_tsum (fun n ↦ ?_) (summable_slice hψ k β) (fun n p ↦ ?_)
  · unfold dot; fun_prop
  · rw [norm_mul, norm_exp_neg_I_mul, one_mul]

/-- The coefficients of equation (S2.x): `c_z(q) = [Ĥ_qⁿ]_{(0,jα),z} e^{-i(G_k+G_l)·τ_{jα}}` for
the labels `z = (G, jα)`, and `0` for the other labels. -/
noncomputable def dcoef (D : TBData ι A) (b' : HilbertBasis D.toRModel.Lab ℂ H') (q : ℂ) (n : ℕ)
    (j : ι) (α : A) (z : D.toRModel.Lab) : ℂ :=
  D.hcol b' q n (D.toRModel.zeroLab j α) z
    * (if z.1.lay = j ∧ z.1.orb = α then exp (-(I * (dot (∑ t, z.1.G t) (D.τ j α) : ℝ))) else 0)

theorem norm_dcoef_le (D : TBData ι A) (b' : HilbertBasis D.toRModel.Lab ℂ H') (q : ℂ) (n : ℕ)
    (j : ι) (α : A) (z : D.toRModel.Lab) :
    ‖D.dcoef b' q n j α z‖ ≤ ‖D.hcol b' q n (D.toRModel.zeroLab j α) z‖ := by
  unfold dcoef
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  split_ifs
  · rw [norm_exp_neg_I_mul]
  · rw [norm_zero]; exact zero_le_one

theorem summable_dcoef (D : TBData ι A) (b' : HilbertBasis D.toRModel.Lab ℂ H') (q : ℂ) (n : ℕ)
    (j : ι) (α : A) : Summable fun z ↦ ‖D.dcoef b' q n j α z‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (D.norm_dcoef_le b' q n j α)
    (D.hcol_row b' q n _).1

theorem tsum_dcoef_le (D : TBData ι A) (b' : HilbertBasis D.toRModel.Lab ℂ H') (q : ℂ) (n : ℕ)
    (j : ι) (α : A) : ∑' z, ‖D.dcoef b' q n j α z‖ ≤ D.toRModel.CH ^ n :=
  (Summable.tsum_le_tsum (D.norm_dcoef_le b' q n j α) (D.summable_dcoef b' q n j α)
    (D.hcol_row b' q n _).1).trans (D.hcol_row b' q n _).2

/-- **Equation (S2.x)**: `e^{iq·(R+τ_{jα})} [𝒢_j Hⁿ e_{(R,jα)}]_α(q)
= ∑_z c_z(q) e^{-i(G_k+G_l)·R}`. -/
theorem bloch_colv_eq (D : TBData ι A) (R : D.RealData) (b : HilbertBasis (Site ι A) ℂ H)
    (b' : HilbertBasis D.toRModel.Lab ℂ H') (j : ι) (n₀ : ℤ × ℤ) (α : A) (n : ℕ) (q : ℂ) :
    exp (I * (dot q (D.pos (j, n₀, α)) : ℝ)) * D.bloch (D.colv R b (j, n₀, α) n) j α q
      = ∑' z, D.dcoef b' q n j α z
          * exp (I * (dot (-(∑ t, z.1.G t)) (pt (D.a₁ j) (D.a₂ j) n₀) : ℝ)) := by
  have hc : (D.cst j : ℂ) ≠ 0 := by exact_mod_cast (D.cst_pos j).ne'
  have hb : D.bloch (D.colv R b (j, n₀, α) n) j α q
      = (D.cst j : ℂ) * D.Wq q (D.colv R b (j, n₀, α) n) (D.toRModel.zeroLab j α) := by
    unfold Wq
    simp only [RModel.zeroLab, sum_const_zero, add_zero]
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [hb, ← (D.hasSum_Wq_colv R b b' (j, n₀, α) q n _).tsum_eq, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun z ↦ ?_
  unfold Wq dcoef hcol
  rw [D.bloch_colv_zero R b]
  by_cases h : z.1.lay = j ∧ z.1.orb = α
  · rw [if_pos h, if_pos h]
    have hcj : (D.cst z.1.lay : ℂ) = D.cst j := by rw [h.1]
    rw [hcj]
    have e : exp (I * (dot q (D.pos (j, n₀, α)) : ℝ))
          * exp (-(I * (dot (q + ∑ t, z.1.G t) (D.pos (j, n₀, α)) : ℝ)))
        = exp (-(I * (dot (∑ t, z.1.G t) (D.τ j α) : ℝ)))
          * exp (I * (dot (-(∑ t, z.1.G t)) (pt (D.a₁ j) (D.a₂ j) n₀) : ℝ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [pos, dot, add_re, add_im, neg_re, neg_im]
      push_cast
      ring
    calc exp (I * (dot q (D.pos (j, n₀, α)) : ℝ)) * (D.cst j : ℂ)
          * (inner ℂ (b' (D.toRModel.zeroLab j α)) ((D.toRModel.Hhat b' q ^ n) (b' z))
            * ((D.cst j : ℂ)⁻¹ * exp (-(I * (dot (q + ∑ t, z.1.G t) (D.pos (j, n₀, α)) : ℝ)))))
        = inner ℂ (b' (D.toRModel.zeroLab j α)) ((D.toRModel.Hhat b' q ^ n) (b' z))
          * (exp (I * (dot q (D.pos (j, n₀, α)) : ℝ))
            * exp (-(I * (dot (q + ∑ t, z.1.G t) (D.pos (j, n₀, α)) : ℝ))))
          * ((D.cst j : ℂ) * (D.cst j : ℂ)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hc, mul_one, e, mul_assoc]
  · rw [if_neg h, if_neg h]
    simp

/-- **Incommensurability (Assumption 2.2)**: `∑_t G_t = 0` with `G_t ∈ ℛ_t^*` only for
`G_t = 0` for all `t`. -/
def Incomm (D : TBData ι A) : Prop :=
  ∀ g : ι → ℂ, (∀ t, g t ∈ D.toRModel.Λ t) → ∑ t, g t = 0 → ∀ t, g t = 0

theorem dot_comm' (u v : ℂ) : dot u v = dot v u := by unfold dot; ring

/-- A vector with `v·R ∈ 2πℤ` for all `R ∈ ℛ_j` is in `ℛ_j^*`. -/
theorem mem_recip_of_isReciprocal (D : TBData ι A) (j : ι) {v : ℂ}
    (hv : IsReciprocal (D.a₁ j) (D.a₂ j) v) : v ∈ D.toRModel.Λ j := by
  obtain ⟨k₁, hk₁⟩ := hv (1, 0)
  obtain ⟨k₂, hk₂⟩ := hv (0, 1)
  simp only [pt, Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero, zero_add] at hk₁ hk₂
  have hw : v - pt (D.b₁ j) (D.b₂ j) (k₁, k₂) = 0 := by
    refine eq_zero_of_dot_eq_zero (D.hA j) ?_ ?_
    · rw [dot_comm', dot_sub_left, dot_pt_left, D.dual₁₁, D.dual₂₁, hk₁]; ring
    · rw [dot_comm', dot_sub_left, dot_pt_left, D.dual₁₂, D.dual₂₂, hk₂]; ring
  rw [sub_eq_zero.mp hw]
  exact D.pt_mem_recip j _

theorem isReciprocal_zero (a b : ℂ) : IsReciprocal a b 0 := fun _ ↦ ⟨0, by simp [dot]⟩

open Classical in
/-- The limit of the averages in Step 2: only the label `(0, jα)` survives. -/
theorem tsum_dcoef_reciprocal (D : TBData ι A) (hinc : D.Incomm)
    (b' : HilbertBasis D.toRModel.Lab ℂ H') (q : ℂ) (n : ℕ) (j : ι) (α : A) :
    (∑' z, if IsReciprocal (D.a₁ j) (D.a₂ j) (-(∑ t, z.1.G t)) then D.dcoef b' q n j α z else 0)
      = D.hcol b' q n (D.toRModel.zeroLab j α) (D.toRModel.zeroLab j α) := by
  classical
  rw [tsum_eq_single (D.toRModel.zeroLab j α)]
  · have h0 : IsReciprocal (D.a₁ j) (D.a₂ j) (-(∑ t, (D.toRModel.zeroLab j α).1.G t)) := by
      simp only [RModel.zeroLab, sum_const_zero, neg_zero]
      exact isReciprocal_zero _ _
    rw [if_pos h0]
    unfold dcoef
    simp [RModel.zeroLab, dot]
  · intro z hz
    by_cases hr : IsReciprocal (D.a₁ j) (D.a₂ j) (-(∑ t, z.1.G t))
    · rw [if_pos hr]
      unfold dcoef
      by_cases h : z.1.lay = j ∧ z.1.orb = α
      · exfalso
        have hm := D.mem_recip_of_isReciprocal j hr
        set g : ι → ℂ := fun t ↦ z.1.G t + if t = j then -(∑ s, z.1.G s) else 0 with hg
        have hgm : ∀ t, g t ∈ D.toRModel.Λ t := fun t ↦ by
          refine add_mem (z.2.1 t) ?_
          by_cases ht : t = j
          · subst ht; rw [if_pos rfl]; exact hm
          · rw [if_neg ht]; exact zero_mem _
        have hgs : ∑ t, g t = 0 := by
          simp only [hg]
          rw [sum_add_distrib, sum_ite_eq' univ j, if_pos (mem_univ j), add_neg_cancel]
        have hzj : z.1.G j = 0 := by rw [← h.1]; exact z.2.2
        have hG : ∀ t, z.1.G t = 0 := fun t ↦ by
          have := hinc g hgm hgs t
          simp only [hg] at this
          by_cases ht : t = j
          · rw [ht]; exact hzj
          · rwa [if_neg ht, add_zero] at this
        exact hz (Subtype.ext (Label.ext' h.1 (funext hG) h.2))
      · rw [if_neg h, mul_zero]
    · rw [if_neg hr]


/-- The series of equation (S2.x) at the lattice point `R = pt a n₀`. -/
noncomputable def S2 (D : TBData ι A) (b' : HilbertBasis D.toRModel.Lab ℂ H') (n : ℕ) (j : ι)
    (α : A) (q : ℂ) (n₀ : ℤ × ℤ) : ℂ :=
  ∑' z, D.dcoef b' q n j α z * exp (I * (dot (-(∑ t, z.1.G t)) (pt (D.a₁ j) (D.a₂ j) n₀) : ℝ))

theorem norm_S2_le (D : TBData ι A) (b' : HilbertBasis D.toRModel.Lab ℂ H') (n : ℕ) (j : ι)
    (α : A) (q : ℂ) (n₀ : ℤ × ℤ) : ‖D.S2 b' n j α q n₀‖ ≤ D.toRModel.CH ^ n := by
  unfold S2
  have h : ∀ z : D.toRModel.Lab, ‖D.dcoef b' q n j α z
      * exp (I * (dot (-(∑ t, z.1.G t)) (pt (D.a₁ j) (D.a₂ j) n₀) : ℝ))‖
      = ‖D.dcoef b' q n j α z‖ := fun z ↦ by rw [norm_mul, norm_exp_I_mul, mul_one]
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · simp_rw [h]; exact D.summable_dcoef b' q n j α
  · simp_rw [h]; exact D.tsum_dcoef_le b' q n j α

theorem S2_eq (D : TBData ι A) (R : D.RealData) (b : HilbertBasis (Site ι A) ℂ H)
    (b' : HilbertBasis D.toRModel.Lab ℂ H') (n : ℕ) (j : ι) (α : A) (n₀ : ℤ × ℤ) :
    (fun q ↦ D.S2 b' n j α q n₀) = fun q ↦
      exp (I * (dot q (D.pos (j, n₀, α)) : ℝ)) * D.bloch (D.colv R b (j, n₀, α) n) j α q :=
  funext fun q ↦ (D.bloch_colv_eq R b b' j n₀ α n q).symm

theorem continuous_S2 (D : TBData ι A) (R : D.RealData) (b : HilbertBasis (Site ι A) ℂ H)
    (b' : HilbertBasis D.toRModel.Lab ℂ H') (n : ℕ) (j : ι) (α : A) (n₀ : ℤ × ℤ) :
    Continuous fun q ↦ D.S2 b' n j α q n₀ := by
  rw [D.S2_eq R b b' n j α n₀]
  have hc : Continuous fun q : ℂ ↦ exp (I * (dot q (D.pos (j, n₀, α)) : ℝ)) := by
    unfold dot; fun_prop
  exact hc.mul (D.continuous_bloch (D.summable_colv R b _ n) j α)

/-- **Step 1, diagonal entries**: `[Hⁿ]_{(R,jα),(R,jα)} = |Γ_j^*|⁻¹ ∫_{Γ_j^*} ∑_z c_z(q) e^{-i(G_k+G_l)·R} dq`. -/
theorem colv_diag_eq (D : TBData ι A) (R : D.RealData) (b : HilbertBasis (Site ι A) ℂ H)
    (b' : HilbertBasis D.toRModel.Lab ℂ H') (n : ℕ) (j : ι) (α : A) (n₀ : ℤ × ℤ) :
    D.colv R b (j, n₀, α) n (j, n₀, α)
      = ((D.recipVol j : ℂ))⁻¹ * ∫ q in cell (D.b₁ j) (D.b₂ j), D.S2 b' n j α q n₀ := by
  rw [D.inversion (D.summable_colv R b (j, n₀, α) n) j n₀ α, D.S2_eq R b b' n j α n₀]

/-- **Step 2 of the proof of Theorem 2.14**: under the incommensurability assumption, the
average of `[Hⁿ]_{(R,jα),(R,jα)}` over the lattice points `R ∈ ℛ_j` with `‖R‖ < r` tends to
`|Γ_j^*|⁻¹ ∫_{Γ_j^*} [Ĥ_qⁿ]_{(0,jα),(0,jα)} dq`. -/
theorem tendsto_layer_avg_pow (D : TBData ι A) (R : D.RealData)
    (b : HilbertBasis (Site ι A) ℂ H) (b' : HilbertBasis D.toRModel.Lab ℂ H') (hinc : D.Incomm)
    (j : ι) (α : A) (n : ℕ) :
    Tendsto (fun r : ℝ ↦ (∑ p ∈ latticeBall (D.a₁ j) (D.a₂ j) r, D.colv R b (j, p, α) n (j, p, α))
        / (#(latticeBall (D.a₁ j) (D.a₂ j) r) : ℂ)) atTop
      (𝓝 (((D.recipVol j : ℂ))⁻¹ * ∫ q in cell (D.b₁ j) (D.b₂ j),
        D.hcol b' q n (D.toRModel.zeroLab j α) (D.toRModel.zeroLab j α))) := by
  classical
  haveI : IsFiniteMeasure (volume.restrict (cell (D.b₁ j) (D.b₂ j))) :=
    isFiniteMeasure_restrict.mpr (volume_cell_lt_top _ _).ne
  have key : ∀ r : ℝ, (∑ p ∈ latticeBall (D.a₁ j) (D.a₂ j) r, D.colv R b (j, p, α) n (j, p, α))
        / (#(latticeBall (D.a₁ j) (D.a₂ j) r) : ℂ)
      = ((D.recipVol j : ℂ))⁻¹ * ∫ q in cell (D.b₁ j) (D.b₂ j),
        (∑ p ∈ latticeBall (D.a₁ j) (D.a₂ j) r, D.S2 b' n j α q p)
          / (#(latticeBall (D.a₁ j) (D.a₂ j) r) : ℂ) := fun r ↦ by
    simp_rw [D.colv_diag_eq R b b' n j α]
    rw [← Finset.mul_sum, mul_div_assoc, integral_div,
      integral_finset_sum _ fun p _ ↦ integrableOn_cell (D.continuous_S2 R b b' n j α p) _ _]
  refine Tendsto.congr (fun r ↦ (key r).symm) (Tendsto.const_mul _ ?_)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ D.toRModel.CH ^ n)
    (Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun r ↦ ae_of_all _ fun q ↦ ?_)
    (integrable_const _) (ae_of_all _ fun q ↦ ?_)
  · exact ((continuous_finset_sum _ fun p _ ↦ D.continuous_S2 R b b' n j α p).div_const
      _).aestronglyMeasurable
  · have hCH := pow_nonneg D.toRModel.CH_nonneg n
    rw [norm_div, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos #(latticeBall (D.a₁ j) (D.a₂ j) r) with h0 | hpos
    · rw [h0, Nat.cast_zero, div_zero]; exact hCH
    · have hpos' : (0 : ℝ) < #(latticeBall (D.a₁ j) (D.a₂ j) r) := by exact_mod_cast hpos
      rw [div_le_iff₀ hpos']
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ fun p _ ↦ D.norm_S2_le b' n j α q p).trans ?_
      rw [nsmul_eq_mul, mul_comm]
  · have h := average_series_tendsto (D.hA j) (D.dcoef b' q n j α)
      (fun z ↦ -(∑ t, z.1.G t)) (D.summable_dcoef b' q n j α)
    rw [D.tsum_dcoef_reciprocal hinc b' q n j α] at h
    exact h


/-! ### Continuity in `q` -/

/-- The transforms `ĥ` are continuous (Fourier transforms of integrable functions). -/
theorem continuous_hhat (D : TBData ι A) (R : D.RealData) (j : ι) (α : A) (k : ι) (β : A) :
    Continuous (D.hhat j α k β) := by
  rw [show D.hhat j α k β = fun ξ ↦ (1 / (4 * (Real.pi : ℂ) ^ 2))
      * ∫ x, R.hre j α k β x * exp (-(I * (dot ξ x : ℝ))) from funext (R.ft j α k β)]
  have hd : ∀ x : ℂ, Continuous fun ξ : ℂ ↦ exp (-(I * (dot ξ x : ℝ))) := fun x ↦ by
    unfold dot; fun_prop
  refine continuous_const.mul (continuous_of_dominated (fun ξ ↦ ?_)
    (fun ξ ↦ ae_of_all _ fun x ↦ ?_) ((integrable_exp_norm R.γr_pos).const_mul R.Cr)
    (ae_of_all _ fun x ↦ continuous_const.mul (hd x)))
  · exact ((R.cont j α k β).mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_dot_right ξ))).neg)).aestronglyMeasurable
  · rw [norm_mul, norm_exp_neg_I_mul, mul_one]; exact R.le j α k β x

theorem continuous_Hhat' (D : TBData ι A) (R : D.RealData)
    (b' : HilbertBasis D.toRModel.Lab ℂ H') : Continuous fun q ↦ D.toRModel.Hhat b' q :=
  (D.isUC fun s α t β ↦ D.continuous_hhat R s α t β).continuous_Hhat b'

theorem continuous_hcol (D : TBData ι A) (R : D.RealData)
    (b' : HilbertBasis D.toRModel.Lab ℂ H') (n : ℕ) (x y : D.toRModel.Lab) :
    Continuous fun q ↦ D.hcol b' q n x y := by
  unfold hcol
  exact continuous_const.inner (((D.continuous_Hhat' R b').pow n).clm_apply continuous_const)

theorem continuous_diag_cfc (D : TBData ι A) (R : D.RealData)
    (b' : HilbertBasis D.toRModel.Lab ℂ H') {M : ℝ} (hM : D.toRModel.CH ≤ M) (f : ℂ → ℂ)
    (hf : ContinuousOn f ((fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-M) M)) (x : D.toRModel.Lab) :
    Continuous fun q ↦ inner ℂ (b' x) (cfc f (D.toRModel.Hhat b' q) (b' x)) := by
  rw [continuous_iff_continuousAt]
  intro q₀
  have hc := D.continuous_Hhat' R b'
  have h := strong_cfc (l := 𝓝 q₀) (T := fun q ↦ D.toRModel.Hhat b' q)
    (fun q ↦ D.toRModel.isSelfAdjoint_Hhat b' q) (D.toRModel.isSelfAdjoint_Hhat b' q₀)
    (fun q ↦ (D.toRModel.norm_Hhat_le b' q).trans hM) ((D.toRModel.norm_Hhat_le b' q₀).trans hM)
    (fun v ↦ (hc.clm_apply (continuous_const (y := v))).tendsto q₀) f hf (b' x)
  exact tendsto_const_nhds.inner h

/-! ### Step 3: the average over `Ω_r` of the diagonal entries of the powers -/

/-- The layers are rotations of one lattice: `a_{1,t} = u_t a_{1,t₀}`, `a_{2,t} = u_t a_{2,t₀}`
with `|u_t| = 1` (true for the twisted trilayer). -/
def Rotated (D : TBData ι A) : Prop :=
  ∃ (t₀ : ι) (u : ι → ℂ), ∀ t, ‖u t‖ = 1 ∧ D.a₁ t = u t * D.a₁ t₀ ∧ D.a₂ t = u t * D.a₂ t₀

theorem pt_mul (u a b : ℂ) (p : ℤ × ℤ) : pt (u * a) (u * b) p = u * pt a b p := by
  simp only [pt]; ring

theorem latticeBall_eq_of_rotated (D : TBData ι A) (hrot : D.Rotated) (t s : ι) (r : ℝ) :
    latticeBall (D.a₁ t) (D.a₂ t) r = latticeBall (D.a₁ s) (D.a₂ s) r := by
  obtain ⟨t₀, u, hu⟩ := hrot
  have h : ∀ t (p : ℤ × ℤ), ‖pt (D.a₁ t) (D.a₂ t) p‖ = ‖pt (D.a₁ t₀) (D.a₂ t₀) p‖ :=
    fun t p ↦ by rw [(hu t).2.1, (hu t).2.2, pt_mul, norm_mul, (hu t).1, one_mul]
  ext p
  rw [mem_latticeBall (D.hA t), mem_latticeBall (D.hA s), h t, h s]

theorem recipVol_eq_of_rotated (D : TBData ι A) (hrot : D.Rotated) (t s : ι) :
    D.recipVol t = D.recipVol s := by
  obtain ⟨t₀, u, hu⟩ := hrot
  have h : ∀ t, (conj (D.a₁ t) * D.a₂ t).im = (conj (D.a₁ t₀) * D.a₂ t₀).im := fun t ↦ by
    rw [(hu t).2.1, (hu t).2.2, map_mul,
      show conj (u t) * conj (D.a₁ t₀) * (u t * D.a₂ t₀)
        = (conj (u t) * u t) * (conj (D.a₁ t₀) * D.a₂ t₀) by ring,
      Complex.conj_mul', (hu t).1]
    simp
  rw [← D.inv_vol_mul t, ← D.inv_vol_mul s, h t, h s]

/-- The average of the diagonal entries of `T` over `Ω_r = {(R, jα) : ‖R‖ < r}`. -/
noncomputable def realAvg (D : TBData ι A) (b : HilbertBasis (Site ι A) ℂ H) (T : H →L[ℂ] H)
    (r : ℝ) : ℂ :=
  (∑ j, ∑ α, ∑ p ∈ latticeBall (D.a₁ j) (D.a₂ j) r, inner ℂ (b (j, p, α)) (T (b (j, p, α))))
    / (∑ j, ∑ _α : A, (#(latticeBall (D.a₁ j) (D.a₂ j) r) : ℂ))

omit [DecidableEq ι] [DecidableEq A] in
theorem avg_eq_of_const (S : ι → A → ℂ) (N : ι → ℂ) (N₀ : ℂ) (hN : ∀ j, N j = N₀) :
    (∑ j, ∑ α, S j α) / (∑ j, ∑ _α : A, N j)
      = (∑ j, ∑ α, S j α / N j) / ((Fintype.card ι : ℂ) * Fintype.card A) := by
  simp only [hN, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div]
  rw [div_div]
  congr 1
  ring

/-- **Step 3 of the proof of Theorem 2.14** for the powers: `Tr Hⁿ = 𝒯 Ĥⁿ`. -/
theorem tendsto_realAvg_pow [Nonempty ι] [Nonempty A] (D : TBData ι A) (R : D.RealData)
    (b : HilbertBasis (Site ι A) ℂ H) (b' : HilbertBasis D.toRModel.Lab ℂ H')
    (hinc : D.Incomm) (hrot : D.Rotated) (n : ℕ) :
    Tendsto (fun r ↦ D.realAvg b (D.Hreal R b ^ n) r) atTop
      (𝓝 (D.calT fun j α q ↦ D.hcol b' q n (D.toRModel.zeroLab j α) (D.toRModel.zeroLab j α))) := by
  obtain ⟨t₀, -⟩ := id hrot
  have hball := D.latticeBall_eq_of_rotated hrot
  have hvol := D.recipVol_eq_of_rotated hrot
  have e : ∀ r, D.realAvg b (D.Hreal R b ^ n) r
      = (∑ j, ∑ α, (∑ p ∈ latticeBall (D.a₁ j) (D.a₂ j) r, D.colv R b (j, p, α) n (j, p, α))
          / (#(latticeBall (D.a₁ j) (D.a₂ j) r) : ℂ))
        / ((Fintype.card ι : ℂ) * Fintype.card A) := fun r ↦
    avg_eq_of_const _ (fun j ↦ (#(latticeBall (D.a₁ j) (D.a₂ j) r) : ℂ))
      (#(latticeBall (D.a₁ t₀) (D.a₂ t₀) r) : ℂ) fun j ↦ by rw [hball j t₀]
  simp_rw [e]
  have hlim := (tendsto_finset_sum univ fun j _ ↦ tendsto_finset_sum univ fun α _ ↦
    D.tendsto_layer_avg_pow R b b' hinc j α n).div_const
      ((Fintype.card ι : ℂ) * Fintype.card A)
  convert hlim using 2
  have hV : (D.recipVol t₀ : ℂ) ≠ 0 := by exact_mod_cast (abs_pos.mpr (D.hB t₀)).ne'
  have hcv : ∀ j, D.cellVol j = D.recipVol t₀ := fun j ↦ by
    rw [cellVol, volume_real_cell (D.hB j)]; exact hvol j t₀
  have hns : (D.nuStar : ℂ)
      = ((Fintype.card ι : ℂ) * (Fintype.card A * D.recipVol t₀))⁻¹ := by
    unfold nuStar
    simp only [hcv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast; ring
  unfold calT
  rw [hns]
  simp_rw [fun j ↦ hvol j t₀, ← Finset.mul_sum]
  have hι : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hA : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp


/-! ### Step 4: polynomials and continuous functions -/

open Polynomial in
theorem inner_aeval (T : H →L[ℂ] H) (p : ℂ[X]) (u v : H) :
    inner ℂ u (aeval T p v) = ∑ i ∈ range (p.natDegree + 1), p.coeff i * inner ℂ u ((T ^ i) v) := by
  rw [aeval_eq_sum_range]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, inner_sum,
    inner_smul_right]

open Polynomial in
theorem realAvg_aeval (D : TBData ι A) (b : HilbertBasis (Site ι A) ℂ H) (T : H →L[ℂ] H)
    (p : ℂ[X]) (r : ℝ) :
    D.realAvg b (aeval T p) r
      = ∑ i ∈ range (p.natDegree + 1), p.coeff i * D.realAvg b (T ^ i) r := by
  unfold realAvg
  simp only [inner_aeval]
  simp_rw [mul_div_assoc', Finset.mul_sum]
  rw [← Finset.sum_div]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]

theorem realAvg_sub (D : TBData ι A) (b : HilbertBasis (Site ι A) ℂ H) (T S : H →L[ℂ] H)
    (r : ℝ) : D.realAvg b (T - S) r = D.realAvg b T r - D.realAvg b S r := by
  unfold realAvg
  simp only [ContinuousLinearMap.sub_apply, inner_sub_right, Finset.sum_sub_distrib]
  rw [sub_div]

theorem norm_realAvg_le (D : TBData ι A) (b : HilbertBasis (Site ι A) ℂ H) (T : H →L[ℂ] H)
    (r : ℝ) : ‖D.realAvg b T r‖ ≤ ‖T‖ := by
  unfold realAvg
  have hden : (∑ j, ∑ _α : A, (#(latticeBall (D.a₁ j) (D.a₂ j) r) : ℂ))
      = ((∑ j, ∑ _α : A, #(latticeBall (D.a₁ j) (D.a₂ j) r) : ℕ) : ℂ) := by push_cast; rfl
  rw [hden, norm_div, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos (∑ j, ∑ _α : A, #(latticeBall (D.a₁ j) (D.a₂ j) r)) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]; exact norm_nonneg _
  · rw [div_le_iff₀ (by exact_mod_cast hpos)]
    have hd : ∀ x : Site ι A, ‖inner ℂ (b x) (T (b x))‖ ≤ ‖T‖ := fun x ↦ by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [b.orthonormal.1 x, one_mul]
      exact (T.le_opNorm _).trans (by rw [b.orthonormal.1 x, mul_one])
    calc ‖∑ j, ∑ α, ∑ p ∈ latticeBall (D.a₁ j) (D.a₂ j) r, inner ℂ (b (j, p, α)) (T (b (j, p, α)))‖
        ≤ ∑ j, ∑ α : A, ∑ p ∈ latticeBall (D.a₁ j) (D.a₂ j) r,
            ‖inner ℂ (b (j, p, α)) (T (b (j, p, α)))‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ (norm_sum_le _ _).trans
            (sum_le_sum fun α _ ↦ norm_sum_le _ _))
      _ ≤ ∑ j, ∑ _α : A, (#(latticeBall (D.a₁ j) (D.a₂ j) r) : ℝ) * ‖T‖ :=
          sum_le_sum fun j _ ↦ sum_le_sum fun α _ ↦
            (sum_le_card_nsmul _ _ _ fun p _ ↦ hd _).trans (by rw [nsmul_eq_mul])
      _ = ‖T‖ * ((∑ j, ∑ _α : A, #(latticeBall (D.a₁ j) (D.a₂ j) r) : ℕ) : ℝ) := by
          simp only [← Finset.sum_mul]; push_cast; ring

theorem calT_sub (D : TBData ι A) {g₁ g₂ : ι → A → ℂ → ℂ} (h₁ : ∀ j α, Continuous (g₁ j α))
    (h₂ : ∀ j α, Continuous (g₂ j α)) :
    D.calT g₁ - D.calT g₂ = D.calT fun j α q ↦ g₁ j α q - g₂ j α q := by
  unfold calT
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_sub (integrableOn_cell (h₁ j α) _ _) (integrableOn_cell (h₂ j α) _ _)]

theorem norm_calT_le (D : TBData ι A) {g : ι → A → ℂ → ℂ} {η : ℝ} (hη : 0 ≤ η)
    (hg : ∀ j α q, ‖g j α q‖ ≤ η) : ‖D.calT g‖ ≤ η := by
  unfold calT
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg D.nuStar_nonneg]
  have h1 : ∀ j α, ‖∫ q in cell (D.b₁ j) (D.b₂ j), g j α q‖ ≤ η * D.cellVol j := fun j α ↦
    norm_setIntegral_le_of_norm_le_const (volume_cell_lt_top _ _) fun q _ ↦ hg j α q
  have h2 : ‖∑ j, ∑ α, ∫ q in cell (D.b₁ j) (D.b₂ j), g j α q‖
      ≤ ∑ j, Fintype.card A * (η * D.cellVol j) :=
    (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ (norm_sum_le _ _).trans
      ((sum_le_sum fun α _ ↦ h1 j α).trans (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])))
  have h3 := D.sum_weights_le_one
  calc D.nuStar * ‖∑ j, ∑ α, ∫ q in cell (D.b₁ j) (D.b₂ j), g j α q‖
      ≤ D.nuStar * ∑ j, Fintype.card A * (η * D.cellVol j) :=
        mul_le_mul_of_nonneg_left h2 D.nuStar_nonneg
    _ = η * ∑ j, Fintype.card A * (D.nuStar * D.cellVol j) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ η * 1 := mul_le_mul_of_nonneg_left h3 hη
    _ = η := mul_one η

open Polynomial in
theorem calT_aeval (D : TBData ι A) (R : D.RealData) (b' : HilbertBasis D.toRModel.Lab ℂ H')
    (p : ℂ[X]) :
    D.calT (fun j α q ↦ inner ℂ (b' (D.toRModel.zeroLab j α))
        (aeval (D.toRModel.Hhat b' q) p (b' (D.toRModel.zeroLab j α))))
      = ∑ i ∈ range (p.natDegree + 1), p.coeff i
          * D.calT (fun j α q ↦ D.hcol b' q i (D.toRModel.zeroLab j α) (D.toRModel.zeroLab j α)) := by
  unfold calT
  simp only [inner_aeval]
  have hI : ∀ j α, ∫ q in cell (D.b₁ j) (D.b₂ j), ∑ i ∈ range (p.natDegree + 1), p.coeff i
        * inner ℂ (b' (D.toRModel.zeroLab j α))
          ((D.toRModel.Hhat b' q ^ i) (b' (D.toRModel.zeroLab j α)))
      = ∑ i ∈ range (p.natDegree + 1), p.coeff i * ∫ q in cell (D.b₁ j) (D.b₂ j),
          D.hcol b' q i (D.toRModel.zeroLab j α) (D.toRModel.zeroLab j α) := fun j α ↦ by
    have hcont : ∀ i, Continuous fun q ↦ p.coeff i * inner ℂ (b' (D.toRModel.zeroLab j α))
        ((D.toRModel.Hhat b' q ^ i) (b' (D.toRModel.zeroLab j α))) := fun i ↦
      continuous_const.mul (D.continuous_hcol R b' i _ _)
    rw [integral_finset_sum _ fun i _ ↦ integrableOn_cell (hcont i) _ _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul]
    rfl
  simp_rw [hI]
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The bound `M = max(‖H‖-bound, ‖Ĥ_q‖-bound)` of Step 4: `σ(H), σ(Ĥ_q) ⊆ [-M, M]`. -/
noncomputable def Mtr (D : TBData ι A) (R : D.RealData) : ℝ := max (D.CR R) D.toRModel.CH

open Polynomial in
/-- **Theorem 2.14, `Tr f(H) = 𝒯 f(Ĥ)`.** Let the layers be rotations of one lattice and let
the incommensurability assumption hold. For every function `f` that is continuous on `[-M, M]`
(in particular every `f ∈ 𝒪(Ĥ)` analytic in a neighbourhood of `[-M, M]`, and `δ_ε(E - ·)`),
the averages of the diagonal entries `[f(H)]_{(R,jα),(R,jα)}` over `Ω_r` converge, as
`r → ∞`, to `𝒯 f(Ĥ) = ν^* ∑_{jα} ∫_{Γ_j^*} [f(Ĥ_q)]_{(0,jα),(0,jα)} dq`. -/
theorem trace_real_eq_calT [Nonempty ι] [Nonempty A] (D : TBData ι A) (R : D.RealData)
    (b : HilbertBasis (Site ι A) ℂ H) (b' : HilbertBasis D.toRModel.Lab ℂ H')
    (hinc : D.Incomm) (hrot : D.Rotated) (f : ℂ → ℂ)
    (hf : ContinuousOn f ((fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-D.Mtr R) (D.Mtr R))) :
    Tendsto (fun r ↦ D.realAvg b (cfc f (D.Hreal R b)) r) atTop
      (𝓝 (D.calT fun j α q ↦ inner ℂ (b' (D.toRModel.zeroLab j α))
        (cfc f (D.toRModel.Hhat b' q) (b' (D.toRModel.zeroLab j α))))) := by
  have hM1 : D.CR R ≤ D.Mtr R := le_max_left _ _
  have hM2 : D.toRModel.CH ≤ D.Mtr R := le_max_right _ _
  refine tendsto_of_uniform_approx _ _ fun η hη ↦ ?_
  obtain ⟨p, hp⟩ := exists_complex_polynomial_near f hf hη
  have hcp : ∀ j α, Continuous fun q ↦ inner ℂ (b' (D.toRModel.zeroLab j α))
      (aeval (D.toRModel.Hhat b' q) p (b' (D.toRModel.zeroLab j α))) := fun j α ↦ by
    have h := D.continuous_diag_cfc R b' hM2 (fun z ↦ p.eval z) p.continuous.continuousOn
      (D.toRModel.zeroLab j α)
    refine h.congr fun q ↦ ?_
    haveI := (D.toRModel.isSelfAdjoint_Hhat b' q).isStarNormal
    rw [cfc_polynomial p (D.toRModel.Hhat b' q)]
  have hcf : ∀ j α, Continuous fun q ↦ inner ℂ (b' (D.toRModel.zeroLab j α))
      (cfc f (D.toRModel.Hhat b' q) (b' (D.toRModel.zeroLab j α))) := fun j α ↦
    D.continuous_diag_cfc R b' hM2 f hf _
  refine ⟨fun r ↦ D.realAvg b (aeval (D.Hreal R b) p) r,
    D.calT fun j α q ↦ inner ℂ (b' (D.toRModel.zeroLab j α))
      (aeval (D.toRModel.Hhat b' q) p (b' (D.toRModel.zeroLab j α))), fun r ↦ ?_, ?_, ?_⟩
  · rw [← D.realAvg_sub]
    exact (D.norm_realAvg_le b _ r).trans (norm_cfc_sub_aeval_le (D.isSelfAdjoint_Hreal R b)
      ((D.norm_Hreal_le R b).trans hM1) f hf p hη.le hp)
  · rw [D.calT_sub hcf hcp]
    refine D.norm_calT_le hη.le fun j α q ↦ ?_
    rw [← inner_sub_right, ← ContinuousLinearMap.sub_apply]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [b'.orthonormal.1, one_mul]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans (le_of_eq ?_)).trans
      (norm_cfc_sub_aeval_le (D.toRModel.isSelfAdjoint_Hhat b' q)
        ((D.toRModel.norm_Hhat_le b' q).trans hM2) f hf p hη.le hp)
    rw [b'.orthonormal.1, mul_one]
  · rw [D.calT_aeval R b' p]
    simp_rw [D.realAvg_aeval b _ p]
    exact tendsto_finset_sum _ fun i _ ↦ (D.tendsto_realAvg_pow R b b' hinc hrot i).const_mul _

end TBData

end DosProofs
