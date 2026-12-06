import DosProofs.AnalyticModel

/-!
# The error of the uniform discretization for `δ_ε` (Lemma 2.2)

`D.diagGauss b j α ε E q = [δ_ε(E - Ĥ_q)]_{(0,jα)}^{(0,jα)}` is the momentum LDoS of the
sublattice `α` of the layer `j` (the integrand of `𝒯 δ_ε(E - Ĥ)`).

The cell `Γ_j^*` is parametrized by `q = x₁ b₁ + x₂ b₂`, `(x₁, x₂) ∈ [0,1)²`, where `b₁`, `b₂`
is the basis of `ℛ_j^*`, and the grid `𝔖_j(N)` of (2.42) is the set of the points with
`x₁, x₂ ∈ {0, 1/N, …, (N-1)/N}`.

* `TBData.continuous_diagGauss`: the momentum LDoS is continuous in `q`.
* `TBData.errorN_entry`: **Lemma 2.2 for `δ_ε`, one layer and one sublattice.** The difference
  of the mean over the grid and the mean over the cell is at most
  `4 M / (e^{2π ρ_g N} - 1)`, `M = 2 e^{1/2}/(ε √(2π))`, for every `ρ_g` below the width of the
  strip of analyticity (Lemma S2.7) in both basis directions.
* `TBData.errorN`: **Lemma 2.2 for `δ_ε`.** The same bound for `|𝒯 δ_ε(E - Ĥ) - 𝒯_N δ_ε(E - Ĥ)|`,
  where the two functionals are sums over the layers and sublattices with nonnegative weights
  of total at most `1` (the weights `ν^* |Γ_j^*|`).
* `inv_exp_sub_one_le`: `1/(e^{aN} - 1) ≤ e^{-aN}/(1 - e^{-a})` for `N ≥ 1`, which gives the
  form `≲ ε⁻¹ e^{-ρ̃ N}` of the manuscript (`TBData.errorN_manuscript`).
-/

namespace DosProofs

open Complex ComplexConjugate Finset MeasureTheory

namespace TBData

variable {ι A : Type*} [Fintype ι] [Fintype A] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The momentum LDoS `[δ_ε(E - Ĥ_q)]_{(0,jα)}^{(0,jα)}` of the sublattice `α` of layer `j`. -/
noncomputable def diagGauss (D : TBData ι A) (b : HilbertBasis D.toRModel.Lab ℂ H) (j : ι)
    (α : A) (ε E : ℝ) (q : ℂ) : ℂ :=
  inner ℂ (b (D.toRModel.zeroLab j α))
    (cfc (fun x : ℝ ↦ gauss ε (E - x)) (D.toRModel.Hhat b q) (b (D.toRModel.zeroLab j α)))

/-- The momentum LDoS is continuous in `q`, if the transforms `ĥ` are continuous. -/
theorem continuous_diagGauss (D : TBData ι A) (hcont : ∀ s α t β, Continuous (D.hhat s α t β))
    (b : HilbertBasis D.toRModel.Lab ℂ H) (j : ι) (α : A) {ε : ℝ} (hε : 0 < ε) (E : ℝ) :
    Continuous (D.diagGauss b j α ε E) := by
  have hH := (D.isUC hcont).continuous_Hhat b
  rw [Metric.continuous_iff] at hH ⊢
  intro q e he
  have hpe : 0 < Real.pi * ε ^ 2 := by positivity
  obtain ⟨δ, hδ, h⟩ := hH q (e * (Real.pi * ε ^ 2)) (by positivity)
  refine ⟨δ, hδ, fun q' hq' ↦ ?_⟩
  have h1 := h q' hq'
  rw [dist_eq_norm] at h1 ⊢
  have h2 := gauss_perturbation_inner (D.toRModel.isSelfAdjoint_Hhat b q')
    (D.toRModel.isSelfAdjoint_Hhat b q) hε E (b (D.toRModel.zeroLab j α))
    (b.orthonormal.norm_eq_one _).le
  refine lt_of_le_of_lt h2 ?_
  rw [div_lt_iff₀ hpe]
  exact h1

omit [Fintype ι] [Fintype A] [DecidableEq ι] in
theorem b₁_ne_zero (D : TBData ι A) (j : ι) : D.b₁ j ≠ 0 := fun h ↦ D.hB j (by simp [h])

omit [Fintype ι] [Fintype A] [DecidableEq ι] in
theorem b₂_ne_zero (D : TBData ι A) (j : ι) : D.b₂ j ≠ 0 := fun h ↦ D.hB j (by simp [h])

/-- **Lemma 2.2 for `δ_ε`, one layer and one sublattice.** -/
theorem errorN_entry (D : TBData ι A) (X : D.Ext)
    (hcont : ∀ s α t β, Continuous (D.hhat s α t β)) (b : HilbertBasis D.toRModel.Lab ℂ H)
    (j : ι) (α : A) {ε : ℝ} (hε : 0 < ε) (E : ℝ) {ρg : ℝ} (hρg0 : 0 < ρg)
    (h1 : ρg < X.ρm / ‖D.b₁ j‖ / 2) (h1' : 2 * X.CC / (X.ρm / ‖D.b₁ j‖) * ρg ≤ ε)
    (h2 : ρg < X.ρm / ‖D.b₂ j‖ / 2) (h2' : 2 * X.CC / (X.ρm / ‖D.b₂ j‖) * ρg ≤ ε) (N : ℕ)
    (hN : 0 < N) :
    ‖(1 / (N : ℂ)) ^ 2 * ∑ k₁ ∈ range N, ∑ k₂ ∈ range N,
          D.diagGauss b j α ε E ((((k₁ : ℝ) / N : ℝ) : ℂ) * D.b₁ j
            + (((k₂ : ℝ) / N : ℝ) : ℂ) * D.b₂ j)
        - ∫ x₂ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1,
          D.diagGauss b j α ε E ((x₁ : ℂ) * D.b₁ j + (x₂ : ℂ) * D.b₂ j)‖
      ≤ 4 * (2 * Real.exp (1 / 2) / (ε * √(2 * Real.pi)))
        / (Real.exp (2 * Real.pi * ρg * N) - 1) := by
  have e10 : pt (D.b₁ j) (D.b₂ j) (1, 0) = D.b₁ j := by simp [pt]
  have e01 : pt (D.b₁ j) (D.b₂ j) (0, 1) = D.b₂ j := by simp [pt]
  refine trapezoid_2d
    (fun x₁ x₂ : ℝ ↦ D.diagGauss b j α ε E ((x₁ : ℂ) * D.b₁ j + (x₂ : ℂ) * D.b₂ j)) ?_ hρg0
    (fun x₂ ↦ ?_) (fun x₁ ↦ ?_) N hN
  · exact (D.continuous_diagGauss hcont b j α hε E).comp (by fun_prop)
  · obtain ⟨g, hg, hgG⟩ := D.stripPeriodic_diag X b j α (1, 0)
      (by rw [e10]; exact D.b₁_ne_zero j) ((x₂ : ℂ) * D.b₂ j) hε E
      (by rw [e10]; exact h1) (by rw [e10]; exact h1')
    refine ⟨g, hg, fun x₁ ↦ ?_⟩
    rw [hgG x₁, e10, add_comm]
    rfl
  · obtain ⟨g, hg, hgG⟩ := D.stripPeriodic_diag X b j α (0, 1)
      (by rw [e01]; exact D.b₂_ne_zero j) ((x₁ : ℂ) * D.b₁ j) hε E
      (by rw [e01]; exact h2) (by rw [e01]; exact h2')
    refine ⟨g, hg, fun x₂ ↦ ?_⟩
    rw [hgG x₂, e01]
    rfl

/-- **Lemma 2.2 for `δ_ε`.** `𝒯` and `𝒯_N` are sums over the layers `j` and the sublattices
`α` of the mean over the cell `Γ_j^*` and of the mean over the grid `𝔖_j(N)`, with the weights
`wt j = ν^* |Γ_j^*| ≥ 0`, `∑_j |𝒜_j| wt j ≤ 1`. -/
theorem errorN (D : TBData ι A) (X : D.Ext) (hcont : ∀ s α t β, Continuous (D.hhat s α t β))
    (b : HilbertBasis D.toRModel.Lab ℂ H) (wt : ι → ℝ) (hwt : ∀ j, 0 ≤ wt j)
    (hsum : ∑ j, Fintype.card A * wt j ≤ 1) {ε : ℝ} (hε : 0 < ε) (E : ℝ) {ρg : ℝ}
    (hρg0 : 0 < ρg) (h1 : ∀ j, ρg < X.ρm / ‖D.b₁ j‖ / 2)
    (h1' : ∀ j, 2 * X.CC / (X.ρm / ‖D.b₁ j‖) * ρg ≤ ε) (h2 : ∀ j, ρg < X.ρm / ‖D.b₂ j‖ / 2)
    (h2' : ∀ j, 2 * X.CC / (X.ρm / ‖D.b₂ j‖) * ρg ≤ ε) (N : ℕ) (hN : 0 < N) :
    ‖∑ j, ∑ α, (wt j : ℂ) * ((1 / (N : ℂ)) ^ 2 * ∑ k₁ ∈ range N, ∑ k₂ ∈ range N,
          D.diagGauss b j α ε E ((((k₁ : ℝ) / N : ℝ) : ℂ) * D.b₁ j
            + (((k₂ : ℝ) / N : ℝ) : ℂ) * D.b₂ j))
        - ∑ j, ∑ α, (wt j : ℂ) * ∫ x₂ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1,
          D.diagGauss b j α ε E ((x₁ : ℂ) * D.b₁ j + (x₂ : ℂ) * D.b₂ j)‖
      ≤ 4 * (2 * Real.exp (1 / 2) / (ε * √(2 * Real.pi)))
        / (Real.exp (2 * Real.pi * ρg * N) - 1) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 4 * (2 * Real.exp (1 / 2) / (ε * √(2 * Real.pi)))
      / (Real.exp (2 * Real.pi * ρg * N) - 1) := ⟨_, rfl⟩
  rw [← hB]
  have hB0 : 0 ≤ B := by
    rw [hB]
    have : 0 < Real.exp (2 * Real.pi * ρg * N) - 1 := by
      have : (0 : ℝ) < 2 * Real.pi * ρg * N := by
        have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        positivity
      linarith [Real.add_one_lt_exp this.ne']
    positivity
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  calc _ ≤ ∑ j, ∑ _α : A, wt j * B := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwt j)]
        refine mul_le_mul_of_nonneg_left ?_ (hwt j)
        rw [hB]
        exact D.errorN_entry X hcont b j α hε E hρg0 (h1 j) (h1' j) (h2 j) (h2' j) N hN
    _ = (∑ j, Fintype.card A * wt j) * B := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        ring
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right hsum hB0
    _ = B := one_mul B

end TBData

/-- `1/(e^{aN} - 1) ≤ e^{-aN}/(1 - e^{-a})` for `a > 0` and `N ≥ 1`. -/
theorem inv_exp_sub_one_le {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 0 < N) :
    1 / (Real.exp (a * N) - 1) ≤ Real.exp (-(a * N)) / (1 - Real.exp (-a)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : Real.exp (-(a * N)) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by nlinarith)
  have h2 : Real.exp (-a) < 1 := by
    have := Real.exp_lt_exp.mpr (show -a < 0 by linarith)
    simpa using this
  have h3 : 0 < Real.exp (-(a * N)) := Real.exp_pos _
  have h4 : Real.exp (a * N) * Real.exp (-(a * N)) = 1 := by rw [← Real.exp_add]; simp
  have h5 : 0 < Real.exp (a * N) - 1 := by
    have : 0 < a * N := by positivity
    linarith [Real.add_one_lt_exp this.ne']
  rw [div_le_div_iff₀ h5 (by linarith)]
  nlinarith [mul_nonneg h3.le (sub_nonneg.mpr h1)]

namespace TBData

variable {ι A : Type*} [Fintype ι] [Fintype A] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Lemma 2.2 for `δ_ε` in the form of the manuscript**:
`|𝒯 δ_ε(E - Ĥ) - 𝒯_N δ_ε(E - Ĥ)| ≤ C ε⁻¹ e^{-ρ̃ N}` with `ρ̃ = 2π ρ_g` and
`C = 8 e^{1/2} / (√(2π) (1 - e^{-ρ̃}))`. -/
theorem errorN_manuscript (D : TBData ι A) (X : D.Ext)
    (hcont : ∀ s α t β, Continuous (D.hhat s α t β)) (b : HilbertBasis D.toRModel.Lab ℂ H)
    (wt : ι → ℝ) (hwt : ∀ j, 0 ≤ wt j) (hsum : ∑ j, Fintype.card A * wt j ≤ 1) {ε : ℝ}
    (hε : 0 < ε) (E : ℝ) {ρg : ℝ} (hρg0 : 0 < ρg) (h1 : ∀ j, ρg < X.ρm / ‖D.b₁ j‖ / 2)
    (h1' : ∀ j, 2 * X.CC / (X.ρm / ‖D.b₁ j‖) * ρg ≤ ε) (h2 : ∀ j, ρg < X.ρm / ‖D.b₂ j‖ / 2)
    (h2' : ∀ j, 2 * X.CC / (X.ρm / ‖D.b₂ j‖) * ρg ≤ ε) (N : ℕ) (hN : 0 < N) :
    ‖∑ j, ∑ α, (wt j : ℂ) * ((1 / (N : ℂ)) ^ 2 * ∑ k₁ ∈ range N, ∑ k₂ ∈ range N,
          D.diagGauss b j α ε E ((((k₁ : ℝ) / N : ℝ) : ℂ) * D.b₁ j
            + (((k₂ : ℝ) / N : ℝ) : ℂ) * D.b₂ j))
        - ∑ j, ∑ α, (wt j : ℂ) * ∫ x₂ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1,
          D.diagGauss b j α ε E ((x₁ : ℂ) * D.b₁ j + (x₂ : ℂ) * D.b₂ j)‖
      ≤ 8 * Real.exp (1 / 2) / (√(2 * Real.pi) * (1 - Real.exp (-(2 * Real.pi * ρg))))
        * (ε⁻¹ * Real.exp (-(2 * Real.pi * ρg * N))) := by
  refine (D.errorN X hcont b wt hwt hsum hε E hρg0 h1 h1' h2 h2' N hN).trans ?_
  have ha : 0 < 2 * Real.pi * ρg := by positivity
  have h := inv_exp_sub_one_le ha hN
  have hlt : Real.exp (-(2 * Real.pi * ρg)) < 1 := by
    have := Real.exp_lt_exp.mpr (show -(2 * Real.pi * ρg) < 0 by linarith)
    simpa using this
  have hM : 0 ≤ 4 * (2 * Real.exp (1 / 2) / (ε * √(2 * Real.pi))) := by positivity
  calc 4 * (2 * Real.exp (1 / 2) / (ε * √(2 * Real.pi)))
        / (Real.exp (2 * Real.pi * ρg * N) - 1)
      = 4 * (2 * Real.exp (1 / 2) / (ε * √(2 * Real.pi)))
        * (1 / (Real.exp (2 * Real.pi * ρg * N) - 1)) := by ring
    _ ≤ 4 * (2 * Real.exp (1 / 2) / (ε * √(2 * Real.pi)))
        * (Real.exp (-(2 * Real.pi * ρg * N)) / (1 - Real.exp (-(2 * Real.pi * ρg)))) :=
        mul_le_mul_of_nonneg_left h hM
    _ = _ := by
        have h0 : 0 < 1 - Real.exp (-(2 * Real.pi * ρg)) := by linarith
        have hs : 0 < √(2 * Real.pi) := by positivity
        field_simp
        norm_num

end TBData

end DosProofs
