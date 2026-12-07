import DosProofs.ContourFamily
import DosProofs.ErrorN

/-!
# The error of the uniform discretization for general `f` (Lemma 2.2)

`D.diagF b j α f q = [f(Ĥ_q)]_{(0,jα)}^{(0,jα)}` is the integrand of `𝒯 f(Ĥ)`. The function `f`
is holomorphic in a disc `|z - c| < R` and continuous on its closure, the contour `𝒞` is the
circle `|z - c| = R`, and `ε > 0` is a lower bound of the distance from `𝒞` to the spectra of
the `Ĥ_q`: the spectra lie in the closed disc of radius `R - ε` about `c`
(`RModel.spectrum_Hhat_subset`: this holds for `c = 0` and `R = C_H + ε`, where `C_H` is the
bound of `‖Ĥ_q‖`).

* `TBData.stripPeriodic_diag_contour`: **Lemma S2.7 and Corollaries S2.1, S2.2 for general `f`.**
* `TBData.continuous_diagF`: the integrand is continuous in `q`.
* `TBData.errorN_entry_contour`, `TBData.errorN_contour`: **Lemma 2.2 for general `f`.**
  `|𝒯 f(Ĥ) - 𝒯_N f(Ĥ)| ≤ 4 M / (e^{2π ρ_g N} - 1)` with `M = 2 R M_f / ε`,
  `M_f = sup_𝒞 |f|`.
* `TBData.errorN_contour_manuscript`: the form `≤ C M_f e^{-ρ̃ N}` of the manuscript, with
  `ρ̃ = 2π ρ_g` and `C = 8 R / (ε (1 - e^{-ρ̃}))`.

The cell `Γ_j^*` and the grid `𝔖_j(N)` are parametrized as in `ErrorN`.
-/

namespace DosProofs

open Complex ComplexConjugate Finset MeasureTheory Metric

/-- A difference of two sums over layers and sublattices with nonnegative weights of total at
most `1` is bounded by the bound of the differences of the terms. -/
theorem norm_weighted_sum_sub_le {ι A : Type*} [Fintype ι] [Fintype A] (wt : ι → ℝ)
    (hwt : ∀ j, 0 ≤ wt j) (hsum : ∑ j, Fintype.card A * wt j ≤ 1) (a b : ι → A → ℂ) {B : ℝ}
    (hB0 : 0 ≤ B) (h : ∀ j α, ‖a j α - b j α‖ ≤ B) :
    ‖∑ j, ∑ α, (wt j : ℂ) * a j α - ∑ j, ∑ α, (wt j : ℂ) * b j α‖ ≤ B := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  calc _ ≤ ∑ j, ∑ _α : A, wt j * B := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwt j)]
        exact mul_le_mul_of_nonneg_left (h j α) (hwt j)
    _ = (∑ j, Fintype.card A * wt j) * B := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        ring
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right hsum hB0
    _ = B := one_mul B

section spectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The spectrum of a bounded operator of norm at most `C` lies in the closed disc of radius
`C`. -/
theorem spectrum_subset_closedBall_of_norm_le {T : H →L[ℂ] H} {C : ℝ} (hT : ‖T‖ ≤ C) :
    spectrum ℂ T ⊆ closedBall 0 C := by
  intro w hw
  have h1 := spectrum.subset_closedBall_norm_mul (𝕜 := ℂ) T hw
  rw [mem_closedBall, dist_zero_right] at h1 ⊢
  have h2 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  calc ‖w‖ ≤ ‖T‖ * ‖(1 : H →L[ℂ] H)‖ := h1
    _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ C := by rw [mul_one]; exact hT

end spectrum

variable {ι A : Type*} [Fintype ι] [Fintype A] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The spectra of the `Ĥ_q` lie in the closed disc of radius `C_H` about `0`, so that the
circle of radius `C_H + ε` about `0` is at distance at least `ε` from them. -/
theorem RModel.spectrum_Hhat_subset (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (ε : ℝ)
    (q : ℂ) : spectrum ℂ (M.Hhat b q) ⊆ closedBall 0 (M.CH + ε - ε) := by
  rw [add_sub_cancel_right]
  exact spectrum_subset_closedBall_of_norm_le (M.norm_Hhat_le b q)

namespace TBData

/-- The entry `[f(Ĥ_q)]_{(0,jα)}^{(0,jα)}` of the sublattice `α` of layer `j`. -/
noncomputable def diagF (D : TBData ι A) (b : HilbertBasis D.toRModel.Lab ℂ H) (j : ι)
    (α : A) (f : ℂ → ℂ) (q : ℂ) : ℂ :=
  inner ℂ (b (D.toRModel.zeroLab j α))
    (cfc f (D.toRModel.Hhat b q) (b (D.toRModel.zeroLab j α)))

/-- The entry `[f(Ĥ_q)]_{(0,jα)}^{(0,jα)}` is continuous in `q`, if the transforms `ĥ` are
continuous and `f` is continuous on a closed disc that contains the spectra. -/
theorem continuous_diagF (D : TBData ι A) (hcont : ∀ s α t β, Continuous (D.hhat s α t β))
    (b : HilbertBasis D.toRModel.Lab ℂ H) (j : ι) (α : A) {c : ℂ} {r : ℝ} {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall c r))
    (hspec : ∀ q, spectrum ℂ (D.toRModel.Hhat b q) ⊆ closedBall c r) :
    Continuous (D.diagF b j α f) := by
  have hH := (D.isUC hcont).continuous_Hhat b
  have h := Continuous.cfc' (isCompact_closedBall c r) f hH hspec hf
    (fun q ↦ (D.toRModel.isSelfAdjoint_Hhat b q).isStarNormal)
  exact (entryCLM (b (D.toRModel.zeroLab j α)) (b (D.toRModel.zeroLab j α))).continuous.comp h

/-- **Lemma S2.7 and Corollaries S2.1, S2.2 for general `f`.** For `v ∈ ℛ_j^*`, `v ≠ 0`, the
function `x ↦ [f(Ĥ_{q + x v})]_{(0,jα)}^{(0,jα)}` is the restriction to the real axis of a
function that is `1`-periodic, continuous for `|Im w| ≤ ρ_g`, holomorphic in the interior and
bounded by `2 R M_f / ε`, for every `ρ_g < ρ_m/(2‖v‖)` with `(2 X.CC ‖v‖/ρ_m) ρ_g ≤ ε/2`. -/
theorem stripPeriodic_diag_contour (D : TBData ι A) (X : D.Ext)
    (b : HilbertBasis D.toRModel.Lab ℂ H) (j : ι) (α : A) (m : ℤ × ℤ)
    (hm : pt (D.b₁ j) (D.b₂ j) m ≠ 0) (q : ℂ) {c : ℂ} {R ε Mf : ℝ} (hR : 0 < R) (hε : 0 < ε)
    {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball c R)) (hMf : ∀ z ∈ sphere c R, ‖f z‖ ≤ Mf)
    (hspec : ∀ q, spectrum ℂ (D.toRModel.Hhat b q) ⊆ closedBall c (R - ε)) {ρg : ℝ}
    (hρg : ρg < X.ρm / ‖pt (D.b₁ j) (D.b₂ j) m‖ / 2)
    (hρε : 2 * X.CC / (X.ρm / ‖pt (D.b₁ j) (D.b₂ j) m‖) * ρg ≤ ε / 2) :
    ∃ g : ℂ → ℂ, StripPeriodic g ρg (2 * R * Mf / ε)
      ∧ ∀ x : ℝ, g x = D.diagF b j α f (q + x * pt (D.b₁ j) (D.b₂ j) m) := by
  have hv0 : 0 < ‖pt (D.b₁ j) (D.b₂ j) m‖ := norm_pos_iff.mpr hm
  have hF := D.stripFamily_Tc X b hm q
  have hfs : ContinuousOn f (sphere c R) := hf.continuousOn.mono (by
    rw [closure_ball c hR.ne']; exact sphere_subset_closedBall)
  have hsp : ∀ x : ℝ, spectrum ℂ (D.Tc X b (pt (D.b₁ j) (D.b₂ j) m) q x)
      ⊆ closedBall c (R - ε) := fun x ↦ by rw [D.Tc_real]; exact hspec _
  refine ⟨fun w ↦ contourEntry f c R (D.Tc X b (pt (D.b₁ j) (D.b₂ j) m) q w)
      (b (D.toRModel.zeroLab j α)) (b (D.toRModel.zeroLab j α)),
    hF.stripPeriodic_contourEntry (div_pos X.ρm_pos hv0) hR hε hfs hMf hsp hρg hρε
      (b.orthonormal.norm_eq_one _) (fun w hw ↦ ?_), fun x ↦ ?_⟩
  · exact D.exists_unitary_Tc X b j α m q ((lt_div_iff₀ hv0).mp hw)
  · beta_reduce
    rw [contourEntry_eq_cfc (hF.sa x) hR hε (hsp x) hf, D.Tc_real]
    rfl

/-- **Lemma 2.2 for general `f`, one layer and one sublattice.** -/
theorem errorN_entry_contour (D : TBData ι A) (X : D.Ext)
    (hcont : ∀ s α t β, Continuous (D.hhat s α t β)) (b : HilbertBasis D.toRModel.Lab ℂ H)
    (j : ι) (α : A) {c : ℂ} {R ε Mf : ℝ} (hR : 0 < R) (hε : 0 < ε) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hMf : ∀ z ∈ sphere c R, ‖f z‖ ≤ Mf)
    (hspec : ∀ q, spectrum ℂ (D.toRModel.Hhat b q) ⊆ closedBall c (R - ε)) {ρg : ℝ}
    (hρg0 : 0 < ρg) (h1 : ρg < X.ρm / ‖D.b₁ j‖ / 2)
    (h1' : 2 * X.CC / (X.ρm / ‖D.b₁ j‖) * ρg ≤ ε / 2) (h2 : ρg < X.ρm / ‖D.b₂ j‖ / 2)
    (h2' : 2 * X.CC / (X.ρm / ‖D.b₂ j‖) * ρg ≤ ε / 2) (N : ℕ) (hN : 0 < N) :
    ‖(1 / (N : ℂ)) ^ 2 * ∑ k₁ ∈ range N, ∑ k₂ ∈ range N,
          D.diagF b j α f ((((k₁ : ℝ) / N : ℝ) : ℂ) * D.b₁ j + (((k₂ : ℝ) / N : ℝ) : ℂ) * D.b₂ j)
        - ∫ x₂ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1,
          D.diagF b j α f ((x₁ : ℂ) * D.b₁ j + (x₂ : ℂ) * D.b₂ j)‖
      ≤ 4 * (2 * R * Mf / ε) / (Real.exp (2 * Real.pi * ρg * N) - 1) := by
  have e10 : pt (D.b₁ j) (D.b₂ j) (1, 0) = D.b₁ j := by simp [pt]
  have e01 : pt (D.b₁ j) (D.b₂ j) (0, 1) = D.b₂ j := by simp [pt]
  have hfc : ContinuousOn f (closedBall c (R - ε)) := hf.continuousOn.mono (by
    rw [closure_ball c hR.ne']; exact closedBall_subset_closedBall (by linarith))
  refine trapezoid_2d
    (fun x₁ x₂ : ℝ ↦ D.diagF b j α f ((x₁ : ℂ) * D.b₁ j + (x₂ : ℂ) * D.b₂ j)) ?_ hρg0
    (fun x₂ ↦ ?_) (fun x₁ ↦ ?_) N hN
  · exact (D.continuous_diagF hcont b j α hfc hspec).comp (by fun_prop)
  · obtain ⟨g, hg, hgG⟩ := D.stripPeriodic_diag_contour X b j α (1, 0)
      (by rw [e10]; exact D.b₁_ne_zero j) ((x₂ : ℂ) * D.b₂ j) hR hε hf hMf hspec
      (by rw [e10]; exact h1) (by rw [e10]; exact h1')
    refine ⟨g, hg, fun x₁ ↦ ?_⟩
    rw [hgG x₁, e10, add_comm]
  · obtain ⟨g, hg, hgG⟩ := D.stripPeriodic_diag_contour X b j α (0, 1)
      (by rw [e01]; exact D.b₂_ne_zero j) ((x₁ : ℂ) * D.b₁ j) hR hε hf hMf hspec
      (by rw [e01]; exact h2) (by rw [e01]; exact h2')
    refine ⟨g, hg, fun x₂ ↦ ?_⟩
    rw [hgG x₂, e01]

/-- **Lemma 2.2 for general `f`.** `𝒯` and `𝒯_N` are sums over the layers `j` and the
sublattices `α` of the mean over the cell `Γ_j^*` and of the mean over the grid `𝔖_j(N)`, with
the weights `wt j = ν^* |Γ_j^*| ≥ 0`, `∑_j |𝒜_j| wt j ≤ 1`. -/
theorem errorN_contour (D : TBData ι A) (X : D.Ext)
    (hcont : ∀ s α t β, Continuous (D.hhat s α t β)) (b : HilbertBasis D.toRModel.Lab ℂ H)
    (wt : ι → ℝ) (hwt : ∀ j, 0 ≤ wt j) (hsum : ∑ j, Fintype.card A * wt j ≤ 1) {c : ℂ}
    {R ε Mf : ℝ} (hR : 0 < R) (hε : 0 < ε) {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball c R))
    (hMf : ∀ z ∈ sphere c R, ‖f z‖ ≤ Mf)
    (hspec : ∀ q, spectrum ℂ (D.toRModel.Hhat b q) ⊆ closedBall c (R - ε)) {ρg : ℝ}
    (hρg0 : 0 < ρg) (h1 : ∀ j, ρg < X.ρm / ‖D.b₁ j‖ / 2)
    (h1' : ∀ j, 2 * X.CC / (X.ρm / ‖D.b₁ j‖) * ρg ≤ ε / 2)
    (h2 : ∀ j, ρg < X.ρm / ‖D.b₂ j‖ / 2)
    (h2' : ∀ j, 2 * X.CC / (X.ρm / ‖D.b₂ j‖) * ρg ≤ ε / 2) (N : ℕ) (hN : 0 < N) :
    ‖∑ j, ∑ α, (wt j : ℂ) * ((1 / (N : ℂ)) ^ 2 * ∑ k₁ ∈ range N, ∑ k₂ ∈ range N,
          D.diagF b j α f ((((k₁ : ℝ) / N : ℝ) : ℂ) * D.b₁ j
            + (((k₂ : ℝ) / N : ℝ) : ℂ) * D.b₂ j))
        - ∑ j, ∑ α, (wt j : ℂ) * ∫ x₂ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1,
          D.diagF b j α f ((x₁ : ℂ) * D.b₁ j + (x₂ : ℂ) * D.b₂ j)‖
      ≤ 4 * (2 * R * Mf / ε) / (Real.exp (2 * Real.pi * ρg * N) - 1) := by
  have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf (c + R) (by simp [abs_of_pos hR]))
  have hB0 : 0 ≤ 4 * (2 * R * Mf / ε) / (Real.exp (2 * Real.pi * ρg * N) - 1) := by
    have : 0 < Real.exp (2 * Real.pi * ρg * N) - 1 := by
      have : (0 : ℝ) < 2 * Real.pi * ρg * N := by
        have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        positivity
      linarith [Real.add_one_lt_exp this.ne']
    positivity
  exact norm_weighted_sum_sub_le wt hwt hsum _ _ hB0 fun j α ↦
    D.errorN_entry_contour X hcont b j α hR hε hf hMf hspec hρg0 (h1 j) (h1' j) (h2 j) (h2' j)
      N hN

/-- **Lemma 2.2 for general `f` in the form of the manuscript**:
`|𝒯 f(Ĥ) - 𝒯_N f(Ĥ)| ≤ C sup_𝒞 |f| e^{-ρ̃ N}` with `ρ̃ = 2π ρ_g` and
`C = 8 R / (ε (1 - e^{-ρ̃}))`, where `R` is the radius of the circle `𝒞` and `ε` its distance
to the spectra. -/
theorem errorN_contour_manuscript (D : TBData ι A) (X : D.Ext)
    (hcont : ∀ s α t β, Continuous (D.hhat s α t β)) (b : HilbertBasis D.toRModel.Lab ℂ H)
    (wt : ι → ℝ) (hwt : ∀ j, 0 ≤ wt j) (hsum : ∑ j, Fintype.card A * wt j ≤ 1) {c : ℂ}
    {R ε Mf : ℝ} (hR : 0 < R) (hε : 0 < ε) {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball c R))
    (hMf : ∀ z ∈ sphere c R, ‖f z‖ ≤ Mf)
    (hspec : ∀ q, spectrum ℂ (D.toRModel.Hhat b q) ⊆ closedBall c (R - ε)) {ρg : ℝ}
    (hρg0 : 0 < ρg) (h1 : ∀ j, ρg < X.ρm / ‖D.b₁ j‖ / 2)
    (h1' : ∀ j, 2 * X.CC / (X.ρm / ‖D.b₁ j‖) * ρg ≤ ε / 2)
    (h2 : ∀ j, ρg < X.ρm / ‖D.b₂ j‖ / 2)
    (h2' : ∀ j, 2 * X.CC / (X.ρm / ‖D.b₂ j‖) * ρg ≤ ε / 2) (N : ℕ) (hN : 0 < N) :
    ‖∑ j, ∑ α, (wt j : ℂ) * ((1 / (N : ℂ)) ^ 2 * ∑ k₁ ∈ range N, ∑ k₂ ∈ range N,
          D.diagF b j α f ((((k₁ : ℝ) / N : ℝ) : ℂ) * D.b₁ j
            + (((k₂ : ℝ) / N : ℝ) : ℂ) * D.b₂ j))
        - ∑ j, ∑ α, (wt j : ℂ) * ∫ x₂ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1,
          D.diagF b j α f ((x₁ : ℂ) * D.b₁ j + (x₂ : ℂ) * D.b₂ j)‖
      ≤ 8 * R / (ε * (1 - Real.exp (-(2 * Real.pi * ρg))))
        * (Mf * Real.exp (-(2 * Real.pi * ρg * N))) := by
  refine (D.errorN_contour X hcont b wt hwt hsum hR hε hf hMf hspec hρg0 h1 h1' h2 h2' N
    hN).trans ?_
  have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf (c + R) (by simp [abs_of_pos hR]))
  have ha : 0 < 2 * Real.pi * ρg := by positivity
  have h := inv_exp_sub_one_le ha hN
  have hlt : Real.exp (-(2 * Real.pi * ρg)) < 1 := by
    have := Real.exp_lt_exp.mpr (show -(2 * Real.pi * ρg) < 0 by linarith)
    simpa using this
  have hM : 0 ≤ 4 * (2 * R * Mf / ε) := by positivity
  calc 4 * (2 * R * Mf / ε) / (Real.exp (2 * Real.pi * ρg * N) - 1)
      = 4 * (2 * R * Mf / ε) * (1 / (Real.exp (2 * Real.pi * ρg * N) - 1)) := by ring
    _ ≤ 4 * (2 * R * Mf / ε)
        * (Real.exp (-(2 * Real.pi * ρg * N)) / (1 - Real.exp (-(2 * Real.pi * ρg)))) :=
        mul_le_mul_of_nonneg_left h hM
    _ = _ := by
        have h0 : 0 < 1 - Real.exp (-(2 * Real.pi * ρg)) := by linarith
        field_simp
        ring

end TBData

end DosProofs
