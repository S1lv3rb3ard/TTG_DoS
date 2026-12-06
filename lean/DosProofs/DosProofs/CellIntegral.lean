import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Prod
import DosProofs.ErrorNContour

/-!
# The integral over the cell `Γ_j^*` and the functionals `𝒯`, `𝒯_N`

`cell b₁ b₂ = B [0,1)²` is the unit cell of the lattice with the basis `b₁`, `b₂`.

* `integral_cell`: `∫_{B[0,1)²} F(q) dq = |det B| ∫₀¹ ∫₀¹ F(x₁ b₁ + x₂ b₂) dx₁ dx₂`, where
  `det B = Im(conj b₁ · b₂)`; `volume_real_cell`: `|B[0,1)²| = |det B|`.
* `TBData.calT`, `TBData.calTN`: the functional `𝒯` of the manuscript,
  `ν^* ∑_{jα} ∫_{Γ_j^*} g_{jα}(q) dq`, `ν^* = (∑_j |𝒜_j| |Γ_j^*|)⁻¹`, and its uniform
  discretization `𝒯_N` on the grids `𝔖_j(N)` of (2.42), for a family of integrands `g_{jα}`.
* `TBData.calT_one`: `𝒯` takes the value `1` for the integrands `1`.
* `TBData.errorN_calT_contour`: **Lemma 2.2 for general `f`**, and
  `TBData.errorN_calT_gauss`: **Lemma 2.2 for `δ_ε`**, as statements about `𝒯` and `𝒯_N`.
-/

namespace DosProofs

open Complex ComplexConjugate MeasureTheory Finset Metric

/-- The real-linear map `x + i y ↦ x b₁ + y b₂` of the plane. -/
noncomputable def cellMap (b₁ b₂ : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight b₁ + Complex.imCLM.smulRight b₂

theorem cellMap_apply (b₁ b₂ z : ℂ) :
    cellMap b₁ b₂ z = (z.re : ℂ) * b₁ + (z.im : ℂ) * b₂ := by
  simp [cellMap]

theorem det_cellMap (b₁ b₂ : ℂ) : (cellMap b₁ b₂).det = (conj b₁ * b₂).im := by
  have h : (cellMap b₁ b₂).det
      = (LinearMap.toMatrix basisOneI basisOneI (cellMap b₁ b₂ : ℂ →ₗ[ℝ] ℂ)).det := by
    rw [LinearMap.det_toMatrix]
  rw [h, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, cellMap_apply]
  ring

theorem cellMap_injective {b₁ b₂ : ℂ} (h : (conj b₁ * b₂).im ≠ 0) :
    Function.Injective (cellMap b₁ b₂) := by
  intro z w hzw
  rw [cellMap_apply, cellMap_apply] at hzw
  have hre := congrArg Complex.re hzw
  have him := congrArg Complex.im hzw
  simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_im, mul_im,
    add_zero] at hre him
  have hd : (conj b₁ * b₂).im = b₁.re * b₂.im - b₁.im * b₂.re := by simp; ring
  rw [hd] at h
  have h1 : (z.re - w.re) * (b₁.re * b₂.im - b₁.im * b₂.re) = 0 := by
    linear_combination b₂.im * hre - b₂.re * him
  have h2 : (z.im - w.im) * (b₁.re * b₂.im - b₁.im * b₂.re) = 0 := by
    linear_combination b₁.re * him - b₁.im * hre
  have h1' := (mul_eq_zero.mp h1).resolve_right h
  have h2' := (mul_eq_zero.mp h2).resolve_right h
  exact Complex.ext (by linarith) (by linarith)

/-- The cell `B [0,1)²` of the lattice with the basis `b₁`, `b₂`. -/
def cell (b₁ b₂ : ℂ) : Set ℂ :=
  (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * b₁ + (p.2 : ℂ) * b₂) '' (Set.Ico 0 1 ×ˢ Set.Ico 0 1)

theorem cell_eq_image (b₁ b₂ : ℂ) :
    cell b₁ b₂ = cellMap b₁ b₂ '' (measurableEquivRealProd ⁻¹' (Set.Ico 0 1 ×ˢ Set.Ico 0 1)) := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨p.1, p.2⟩, ?_, ?_⟩
    · simpa using hp
    · rw [cellMap_apply]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(z.re, z.im), ?_, ?_⟩
    · simpa using hz
    · rw [cellMap_apply]

/-- **Change of variables for the image of a set of lattice coordinates.**
`∫_{B S} F(q) dq = |det B| ∫_S F(x₁ b₁ + x₂ b₂) dx`. -/
theorem integral_image_cellMap {b₁ b₂ : ℂ} (h : (conj b₁ * b₂).im ≠ 0) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) (F : ℂ → ℂ) :
    ∫ q in (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * b₁ + (p.2 : ℂ) * b₂) '' S, F q
      = |(conj b₁ * b₂).im| • ∫ p in S, F ((p.1 : ℂ) * b₁ + (p.2 : ℂ) * b₂) := by
  have hS' : MeasurableSet (measurableEquivRealProd ⁻¹' S) := measurableEquivRealProd.measurable hS
  have himg : (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * b₁ + (p.2 : ℂ) * b₂) '' S
      = cellMap b₁ b₂ '' (measurableEquivRealProd ⁻¹' S) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨p.1, p.2⟩, ?_, ?_⟩
      · simpa using hp
      · rw [cellMap_apply]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(z.re, z.im), ?_, ?_⟩
      · simpa using hz
      · rw [cellMap_apply]
  rw [himg, integral_image_eq_integral_abs_det_fderiv_smul volume hS'
    (fun x _ ↦ (cellMap b₁ b₂).hasFDerivAt.hasFDerivWithinAt) (cellMap_injective h).injOn F]
  simp only [det_cellMap, cellMap_apply]
  have h2 := volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ ↦ |(conj b₁ * b₂).im| • F ((p.1 : ℂ) * b₁ + (p.2 : ℂ) * b₂)) S
  simp only [measurableEquivRealProd_apply] at h2
  rw [h2, integral_smul]

/-- **Change of variables for the cell.**
`∫_{B[0,1)²} F(q) dq = |det B| ∫₀¹ ∫₀¹ F(x₁ b₁ + x₂ b₂) dx₁ dx₂`. -/
theorem integral_cell {b₁ b₂ : ℂ} (h : (conj b₁ * b₂).im ≠ 0) {F : ℂ → ℂ} (hF : Continuous F) :
    ∫ q in cell b₁ b₂, F q
      = |(conj b₁ * b₂).im| • ∫ x₂ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1,
          F ((x₁ : ℂ) * b₁ + (x₂ : ℂ) * b₂) := by
  have hS : MeasurableSet (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) :=
    measurableSet_Ico.prod measurableSet_Ico
  have hS' : MeasurableSet (measurableEquivRealProd ⁻¹' (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)) :=
    measurableEquivRealProd.measurable hS
  rw [cell_eq_image, integral_image_eq_integral_abs_det_fderiv_smul volume hS'
    (fun x _ ↦ (cellMap b₁ b₂).hasFDerivAt.hasFDerivWithinAt) (cellMap_injective h).injOn F]
  simp only [det_cellMap, cellMap_apply]
  have h2 := volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ ↦ |(conj b₁ * b₂).im| • F ((p.1 : ℂ) * b₁ + (p.2 : ℂ) * b₂))
    (Set.Ico 0 1 ×ˢ Set.Ico 0 1)
  simp only [measurableEquivRealProd_apply] at h2
  have hcont : Continuous fun p : ℝ × ℝ ↦
      |(conj b₁ * b₂).im| • F ((p.2 : ℂ) * b₁ + (p.1 : ℂ) * b₂) :=
    Continuous.const_smul (hF.comp (show Continuous fun p : ℝ × ℝ ↦
      (p.2 : ℂ) * b₁ + (p.1 : ℂ) * b₂ by fun_prop)) |(conj b₁ * b₂).im|
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦
      |(conj b₁ * b₂).im| • F ((p.2 : ℂ) * b₁ + (p.1 : ℂ) * b₂)) (Set.Ico 0 1 ×ˢ Set.Ico 0 1)
      (volume.prod volume) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
  have h3 := setIntegral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (Set.Ico (0 : ℝ) 1) (Set.Ico (0 : ℝ) 1)
    (fun p : ℝ × ℝ ↦ |(conj b₁ * b₂).im| • F ((p.1 : ℂ) * b₁ + (p.2 : ℂ) * b₂))
  rw [h2, Measure.volume_eq_prod, ← h3]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [setIntegral_prod _ hint]
  simp only [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_smul]

/-- `|B[0,1)²| = |det B|`. -/
theorem volume_real_cell {b₁ b₂ : ℂ} (h : (conj b₁ * b₂).im ≠ 0) :
    volume.real (cell b₁ b₂) = |(conj b₁ * b₂).im| := by
  have h1 := integral_cell h (F := fun _ ↦ (1 : ℂ)) continuous_const
  simp only [intervalIntegral.integral_const, sub_zero, one_smul, setIntegral_const,
    Complex.real_smul, mul_one] at h1
  exact_mod_cast h1

namespace TBData

variable {ι A : Type*} [Fintype ι] [Fintype A]

/-- The area `|Γ_j^*|` of the cell of layer `j`. -/
noncomputable def cellVol (D : TBData ι A) (j : ι) : ℝ := volume.real (cell (D.b₁ j) (D.b₂ j))

/-- `ν^* = (∑_j |𝒜_j| |Γ_j^*|)⁻¹`. -/
noncomputable def nuStar (D : TBData ι A) : ℝ := (∑ j, Fintype.card A * D.cellVol j)⁻¹

/-- The functional `𝒯` for the integrands `g_{jα}`:
`ν^* ∑_{jα} ∫_{Γ_j^*} g_{jα}(q) dq`. -/
noncomputable def calT (D : TBData ι A) (g : ι → A → ℂ → ℂ) : ℂ :=
  (D.nuStar : ℂ) * ∑ j, ∑ α, ∫ q in cell (D.b₁ j) (D.b₂ j), g j α q

/-- The uniform discretization `𝒯_N` for the integrands `g_{jα}`:
`(ν^*/N²) ∑_j |Γ_j^*| ∑_α ∑_{q ∈ 𝔖_j(N)} g_{jα}(q)`. -/
noncomputable def calTN (D : TBData ι A) (g : ι → A → ℂ → ℂ) (N : ℕ) : ℂ :=
  (D.nuStar : ℂ) / (N : ℂ) ^ 2 * ∑ j, (D.cellVol j : ℂ) * ∑ α,
    ∑ k₁ ∈ range N, ∑ k₂ ∈ range N,
      g j α ((((k₁ : ℝ) / N : ℝ) : ℂ) * D.b₁ j + (((k₂ : ℝ) / N : ℝ) : ℂ) * D.b₂ j)

omit [Fintype ι] [Fintype A] in
theorem cellVol_eq (D : TBData ι A) (j : ι) :
    D.cellVol j = |(conj (D.b₁ j) * D.b₂ j).im| := volume_real_cell (D.hB j)

omit [Fintype ι] [Fintype A] in
theorem cellVol_nonneg (D : TBData ι A) (j : ι) : 0 ≤ D.cellVol j := by
  rw [D.cellVol_eq]; exact abs_nonneg _

theorem nuStar_nonneg (D : TBData ι A) : 0 ≤ D.nuStar :=
  inv_nonneg.mpr (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (Nat.cast_nonneg _) (D.cellVol_nonneg j))

theorem sum_weights_le_one (D : TBData ι A) :
    ∑ j, Fintype.card A * (D.nuStar * D.cellVol j) ≤ 1 := by
  have : ∑ j, Fintype.card A * (D.nuStar * D.cellVol j)
      = D.nuStar * ∑ j, Fintype.card A * D.cellVol j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [this]
  exact inv_mul_le_one

theorem calT_eq (D : TBData ι A) {g : ι → A → ℂ → ℂ} (hg : ∀ j α, Continuous (g j α)) :
    D.calT g = ∑ j, ∑ α, ((D.nuStar * D.cellVol j : ℝ) : ℂ) * ∫ x₂ in (0 : ℝ)..1,
      ∫ x₁ in (0 : ℝ)..1, g j α ((x₁ : ℂ) * D.b₁ j + (x₂ : ℂ) * D.b₂ j) := by
  unfold calT
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_cell (D.hB j) (hg j α), ← D.cellVol_eq, Complex.real_smul]
  push_cast
  ring

theorem calTN_eq (D : TBData ι A) (g : ι → A → ℂ → ℂ) (N : ℕ) :
    D.calTN g N = ∑ j, ∑ α, ((D.nuStar * D.cellVol j : ℝ) : ℂ) * ((1 / (N : ℂ)) ^ 2
      * ∑ k₁ ∈ range N, ∑ k₂ ∈ range N,
        g j α ((((k₁ : ℝ) / N : ℝ) : ℂ) * D.b₁ j + (((k₂ : ℝ) / N : ℝ) : ℂ) * D.b₂ j)) := by
  unfold calTN
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  push_cast
  ring

/-- `𝒯` takes the value `1` for the integrands `1` (that is, for `f = 1`), if there is at least
one layer and one sublattice. -/
theorem calT_one (D : TBData ι A) [Nonempty ι] [Nonempty A] :
    D.calT (fun _ _ _ ↦ 1) = 1 := by
  unfold calT
  simp only [setIntegral_const, Complex.real_smul, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hpos : 0 < ∑ j, Fintype.card A * D.cellVol j := by
    refine Finset.sum_pos (fun j _ ↦ mul_pos (Nat.cast_pos.mpr Fintype.card_pos) ?_)
      Finset.univ_nonempty
    rw [D.cellVol_eq]
    exact abs_pos.mpr (D.hB j)
  have e : (D.nuStar : ℂ) * ∑ j, (Fintype.card A : ℂ)
        * ((volume.real (cell (D.b₁ j) (D.b₂ j)) : ℝ) : ℂ)
      = ((D.nuStar * ∑ j, Fintype.card A * D.cellVol j : ℝ) : ℂ) := by push_cast; rfl
  rw [e]
  unfold nuStar
  rw [inv_mul_cancel₀ hpos.ne', ofReal_one]

variable [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Lemma 2.2 for general `f`.** `|𝒯 f(Ĥ) - 𝒯_N f(Ĥ)| ≤ C sup_𝒞 |f| e^{-ρ̃ N}` with
`ρ̃ = 2π ρ_g` and `C = 8 R / (ε (1 - e^{-ρ̃}))`, for `f` holomorphic inside the circle `𝒞` of
radius `R` about `c` and continuous up to `𝒞`, where `ε` is the distance from `𝒞` to the
spectra. -/
theorem errorN_calT_contour (D : TBData ι A) (X : D.Ext)
    (hcont : ∀ s α t β, Continuous (D.hhat s α t β)) (b : HilbertBasis D.toRModel.Lab ℂ H)
    {c : ℂ} {R ε Mf : ℝ} (hR : 0 < R) (hε : 0 < ε) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hMf : ∀ z ∈ sphere c R, ‖f z‖ ≤ Mf)
    (hspec : ∀ q, spectrum ℂ (D.toRModel.Hhat b q) ⊆ closedBall c (R - ε)) {ρg : ℝ}
    (hρg0 : 0 < ρg) (h1 : ∀ j, ρg < X.ρm / ‖D.b₁ j‖ / 2)
    (h1' : ∀ j, 2 * X.CC / (X.ρm / ‖D.b₁ j‖) * ρg ≤ ε / 2)
    (h2 : ∀ j, ρg < X.ρm / ‖D.b₂ j‖ / 2)
    (h2' : ∀ j, 2 * X.CC / (X.ρm / ‖D.b₂ j‖) * ρg ≤ ε / 2) (N : ℕ) (hN : 0 < N) :
    ‖D.calT (fun j α ↦ D.diagF b j α f) - D.calTN (fun j α ↦ D.diagF b j α f) N‖
      ≤ 8 * R / (ε * (1 - Real.exp (-(2 * Real.pi * ρg))))
        * (Mf * Real.exp (-(2 * Real.pi * ρg * N))) := by
  have hfc : ContinuousOn f (closedBall c (R - ε)) := hf.continuousOn.mono (by
    rw [closure_ball c hR.ne']; exact closedBall_subset_closedBall (by linarith))
  rw [D.calT_eq fun j α ↦ D.continuous_diagF hcont b j α hfc hspec, D.calTN_eq, norm_sub_rev]
  exact D.errorN_contour_manuscript X hcont b (fun j ↦ D.nuStar * D.cellVol j)
    (fun j ↦ mul_nonneg D.nuStar_nonneg (D.cellVol_nonneg j)) D.sum_weights_le_one hR hε hf hMf
    hspec hρg0 h1 h1' h2 h2' N hN

/-- **Lemma 2.2 for `δ_ε`.** `|𝒯 δ_ε(E - Ĥ) - 𝒯_N δ_ε(E - Ĥ)| ≤ C ε⁻¹ e^{-ρ̃ N}` with
`ρ̃ = 2π ρ_g` and `C = 8 e^{1/2} / (√(2π) (1 - e^{-ρ̃}))`. -/
theorem errorN_calT_gauss (D : TBData ι A) (X : D.Ext)
    (hcont : ∀ s α t β, Continuous (D.hhat s α t β)) (b : HilbertBasis D.toRModel.Lab ℂ H)
    {ε : ℝ} (hε : 0 < ε) (E : ℝ) {ρg : ℝ} (hρg0 : 0 < ρg)
    (h1 : ∀ j, ρg < X.ρm / ‖D.b₁ j‖ / 2) (h1' : ∀ j, 2 * X.CC / (X.ρm / ‖D.b₁ j‖) * ρg ≤ ε)
    (h2 : ∀ j, ρg < X.ρm / ‖D.b₂ j‖ / 2) (h2' : ∀ j, 2 * X.CC / (X.ρm / ‖D.b₂ j‖) * ρg ≤ ε)
    (N : ℕ) (hN : 0 < N) :
    ‖D.calT (fun j α ↦ D.diagGauss b j α ε E) - D.calTN (fun j α ↦ D.diagGauss b j α ε E) N‖
      ≤ 8 * Real.exp (1 / 2) / (√(2 * Real.pi) * (1 - Real.exp (-(2 * Real.pi * ρg))))
        * (ε⁻¹ * Real.exp (-(2 * Real.pi * ρg * N))) := by
  rw [D.calT_eq fun j α ↦ D.continuous_diagGauss hcont b j α hε E, D.calTN_eq, norm_sub_rev]
  exact D.errorN_manuscript X hcont b (fun j ↦ D.nuStar * D.cellVol j)
    (fun j ↦ mul_nonneg D.nuStar_nonneg (D.cellVol_nonneg j)) D.sum_weights_le_one hε E hρg0
    h1 h1' h2 h2' N hN

end TBData

end DosProofs
