import WTruncation.Gap
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# (H1) as a condition on the eigenvalues of the blocks

For a finite set `U` of labels, `blockMatrix b D U` is the matrix `(⟨b x, D b y⟩)_{x, y ∈ U}`.
For the trilayer and `U` the labels `(G, iα)`, `α ∈ 𝒜_i`, of one site, this is the `2 × 2`
matrix whose set of eigenvalues is `σ_i(p)`, `p = q + G_k + G_l`.

* `blockMatrix_isSelfAdjoint`: the block of a self-adjoint operator is Hermitian.
* `inner_apply_eq_sum`: `⟨b x, D φ⟩ = ∑_{y ∈ U} ⟨b x, D b y⟩ ⟨b y, φ⟩` for `φ` supported on `U`.
* `block_lower_bound`: if `D` commutes with the projection onto `U` and the spectrum of the
  block has distance at least `η` from `E`, then `‖(E - D) φ‖ ≥ η ‖φ‖` for `φ` supported on `U`.
* `site_blocks_of_spectrum`: (H1) for the blocks of `IsLayerOperator` gives the hypothesis
  `hblock` of `gap_of_site_blocks`.
-/

namespace WTruncation

open scoped InnerProductSpace

open Complex Metric

section Block

variable {Ω : Type*} [DecidableEq Ω] {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
  [CompleteSpace ℋ] {b : HilbertBasis Ω ℂ ℋ} {D : ℋ →L[ℂ] ℋ} {E η : ℝ}

/-- The block `(⟨b x, D b y⟩)_{x, y ∈ U}` of `D` on a finite set `U` of labels. -/
noncomputable def blockMatrix (b : HilbertBasis Ω ℂ ℋ) (D : ℋ →L[ℂ] ℋ) (U : Finset Ω) :
    Matrix U U ℂ :=
  fun x y ↦ ⟪b x, D (b y)⟫_ℂ

omit [DecidableEq Ω] in
theorem blockMatrix_isSelfAdjoint (hD : IsSelfAdjoint D) (U : Finset Ω) :
    IsSelfAdjoint (blockMatrix b D U) := by
  rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose]
  ext x y
  rw [Matrix.conjTranspose_apply]
  show (starRingEnd ℂ) ⟪b y, D (b x)⟫_ℂ = ⟪b x, D (b y)⟫_ℂ
  rw [inner_conj_symm]
  exact hD.isSymmetric (b x) (b y)

omit [DecidableEq Ω] in
/-- `⟨b x, D φ⟩ = ∑_{y ∈ U} ⟨b x, D b y⟩ ⟨b y, φ⟩` for `φ` supported on `U`. -/
theorem inner_apply_eq_sum (hD : IsSelfAdjoint D) (U : Finset Ω) {φ : ℋ}
    (hφ : proj b (U : Set Ω) φ = φ) (x : Ω) :
    ⟪b x, D φ⟫_ℂ = ∑ y ∈ U, ⟪b x, D (b y)⟫_ℂ * ⟪b y, φ⟫_ℂ := by
  have h0 : ∀ y ∉ U, ⟪D (b x), b y⟫_ℂ * ⟪b y, φ⟫_ℂ = 0 := by
    intro y hy
    have hy' : y ∉ (U : Set Ω) := hy
    rw [← hφ, inner_proj, proj_apply_notMem hy', inner_zero_left, mul_zero]
  have h1 : ⟪b x, D φ⟫_ℂ = ⟪D (b x), φ⟫_ℂ := (hD.isSymmetric (b x) φ).symm
  rw [h1, ← b.tsum_inner_mul_inner (D (b x)) φ, tsum_eq_sum h0]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have h2 : ⟪D (b x), b y⟫_ℂ = ⟪b x, D (b y)⟫_ℂ := hD.isSymmetric (b x) (b y)
  rw [h2]

/-- **(H1) for one block.** Let `D` commute with the projection onto the finite set `U` of
labels. If every point of the spectrum of the block of `D` on `U` (every eigenvalue of the
Hermitian matrix) has distance at least `η` from `E`, then `‖(E - D) φ‖ ≥ η ‖φ‖` for all `φ`
supported on `U`. -/
theorem block_lower_bound (hD : IsSelfAdjoint D) (U : Finset Ω)
    (hcomm : proj b (U : Set Ω) * D = D * proj b (U : Set Ω)) (hη : 0 < η)
    (hsp : ∀ t ∈ spectrum ℂ (blockMatrix b D U), η ≤ ‖(E : ℂ) - t‖) (φ : ℋ)
    (hφ : proj b (U : Set Ω) φ = φ) : η * ‖φ‖ ≤ ‖(E : ℂ) • φ - D φ‖ := by
  set T : EuclideanSpace ℂ U →L[ℂ] EuclideanSpace ℂ U :=
    Matrix.toEuclideanCLM (n := U) (𝕜 := ℂ) (blockMatrix b D U) with hTdef
  have hT : IsSelfAdjoint T :=
    (blockMatrix_isSelfAdjoint hD U).map (Matrix.toEuclideanCLM (n := U) (𝕜 := ℂ))
  have hspT : ∀ t ∈ spectrum ℂ T, η ≤ ‖(E : ℂ) - t‖ := by
    intro t ht
    rw [hTdef, AlgEquiv.spectrum_eq] at ht
    exact hsp t ht
  set c : EuclideanSpace ℂ U := WithLp.toLp 2 (fun x : U ↦ ⟪b x, φ⟫_ℂ) with hcdef
  have main := lower_bound_of_spectrum hT hη hspT c
  -- the two norms
  have hc : ‖c‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← hφ, norm_sq_proj,
      Finset.tsum_subtype' U (fun x ↦ ‖⟪b x, φ⟫_ℂ‖ ^ 2),
      ← Finset.sum_coe_sort U (fun x ↦ ‖⟪b x, φ⟫_ℂ‖ ^ 2)]
  have hψ : proj b (U : Set Ω) ((E : ℂ) • φ - D φ) = (E : ℂ) • φ - D φ := by
    have h1 : proj b (U : Set Ω) (D φ) = D (proj b (U : Set Ω) φ) :=
      congrArg (fun X : ℋ →L[ℂ] ℋ ↦ X φ) hcomm
    rw [map_sub, map_smul, h1, hφ]
  have hf : ‖(E : ℂ) • c - T c‖ ^ 2 = ‖(E : ℂ) • φ - D φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← hψ, norm_sq_proj,
      Finset.tsum_subtype' U (fun x ↦ ‖⟪b x, (E : ℂ) • φ - D φ⟫_ℂ‖ ^ 2),
      ← Finset.sum_coe_sort U (fun x ↦ ‖⟪b x, (E : ℂ) • φ - D φ⟫_ℂ‖ ^ 2)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 2
    rw [inner_sub_right, inner_smul_right, inner_apply_eq_sum hD U hφ x,
      ← Finset.sum_coe_sort U (fun y ↦ ⟪b x, D (b y)⟫_ℂ * ⟪b y, φ⟫_ℂ)]
    rfl
  have e1 : ‖c‖ = ‖φ‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hc
  have e2 : ‖(E : ℂ) • c - T c‖ = ‖(E : ℂ) • φ - D φ‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hf
  rwa [e1, e2] at main

end Block

section Sites

variable {ι Ω : Type*} [Fintype ι] [DecidableEq Ω] {ℋ : Type*} [NormedAddCommGroup ℋ]
  [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {b : HilbertBasis Ω ℂ ℋ} {D V : ℋ →L[ℂ] ℋ}
  {θ : ι → ℝ} {q : ℂ}
  {lay : Ω → ι} {G : Ω → ι → ℂ} {Λ : AddSubgroup ℂ} {K0 : Set ℂ} {τ W₀ s E h η : ℝ}

/-- **(H1) for the blocks of the sites.** `U l g` is the finite set of labels of the site
`(l, g)`. If, for every site at Dirac distance at least `W₀`, the spectrum of the block of `D`
has distance at least `η` from `E`, then every such block satisfies `‖(E - D) φ‖ ≥ η ‖φ‖`. -/
theorem site_blocks_of_spectrum (hH : IsLayerOperator b D V θ q lay G Λ K0 τ s h) (hη : 0 < η)
    (U : ι → (ι → ℂ) → Finset Ω) (hU : ∀ l g x, x ∈ U l g ↔ lay x = l ∧ G x = g)
    (hH1 : ∀ (l : ι) (g : ι → ℂ), W₀ ≤ infDist (q + ∑ t, g t) (layerSet θ K0 l) →
      ∀ t ∈ spectrum ℂ (blockMatrix b D (U l g)), η ≤ ‖(E : ℂ) - t‖)
    (l : ι) (g : ι → ℂ) (hlg : W₀ ≤ infDist (q + ∑ t, g t) (layerSet θ K0 l)) (φ : ℋ)
    (hφ : proj b {x | lay x = l ∧ G x = g} φ = φ) : η * ‖φ‖ ≤ ‖(E : ℂ) • φ - D φ‖ := by
  have hset : {x | lay x = l ∧ G x = g} = ((U l g : Finset Ω) : Set Ω) := by
    ext x
    exact (hU l g x).symm
  rw [hset] at hφ
  refine block_lower_bound hH.saD (U l g) (proj_comm fun x y hxy ↦ ?_) hη (hH1 l g hlg) φ hφ
  obtain ⟨h1, h2⟩ := hH.intra x y hxy
  rw [Finset.mem_coe, Finset.mem_coe, hU, hU, h1, h2]

end Sites

end WTruncation
