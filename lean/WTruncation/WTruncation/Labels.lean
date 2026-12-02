import WTruncation.RingChain
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Operators on the labels

`ℋ` is a Hilbert space with a Hilbert basis `b` indexed by the labels `Ω` (for the trilayer:
`ℋ = ℓ²(Ω*)` with the standard basis). For a set of labels `U`, `proj b U` is the orthogonal
projection onto the closed span of the basis vectors with labels in `U`; the compression
`proj b U * H * proj b U` is the restriction of `H` to `U`, extended by zero.

* `proj_apply_mem`, `proj_apply_notMem`: `proj b U` on the basis vectors.
* `ext_basis`, `eq_zero_of_inner_basis`: operators and vectors are determined by the basis.
* `proj_mul_proj`, `proj_add_proj`, `proj_univ`, `proj_compl`: algebra of the projections.
* `proj_mul_mul_proj_eq_zero`: `proj b U * T * proj b U' = 0` if all entries of `T` between
  `U` and `U'` vanish.
* `proj_comm`: `D` commutes with `proj b U` if no entry of `D` joins `U` with its complement.
* `blk_proj`: the sum of the projections onto pairwise disjoint sets.
* `norm_entry_le`: `|⟨b x, X b x⟩| ≤ ‖P X P‖` for `P = proj b U`, `x ∈ U`.
-/

namespace WTruncation

open scoped InnerProductSpace

variable {Ω : Type*} {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
  (b : HilbertBasis Ω ℂ ℋ)

/-- The orthogonal projection onto the closed span of the basis vectors with labels in `U`. -/
noncomputable def proj (U : Set Ω) : ℋ →L[ℂ] ℋ :=
  ((Submodule.span ℂ (b '' U)).topologicalClosure).starProjection

variable {b} {U U' : Set Ω} {x y : Ω}

theorem proj_apply_mem (hx : x ∈ U) : proj b U (b x) = b x :=
  Submodule.starProjection_eq_self_iff.mpr
    (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, hx, rfl⟩))

theorem proj_apply_notMem (hx : x ∉ U) : proj b U (b x) = 0 := by
  rw [proj, Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_closure,
    Submodule.mem_orthogonal']
  have hle : Submodule.span ℂ (b '' U) ≤ (Submodule.span ℂ {b x})ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact b.orthonormal.2 (fun e ↦ hx (e ▸ hy))
  intro u hu
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hu)

theorem proj_isStarProjection (U : Set Ω) : IsStarProjection (proj b U) :=
  isStarProjection_starProjection

theorem proj_isSelfAdjoint (U : Set Ω) : IsSelfAdjoint (proj b U) :=
  (proj_isStarProjection U).isSelfAdjoint

theorem proj_idem (U : Set Ω) : proj b U * proj b U = proj b U :=
  (proj_isStarProjection U).isIdempotentElem

theorem norm_proj_le (U : Set Ω) : ‖proj b U‖ ≤ 1 :=
  IsStarProjection.norm_le _ (proj_isStarProjection U)

omit [CompleteSpace ℋ] in
/-- Two bounded operators that agree on the basis vectors are equal. -/
theorem ext_basis (b : HilbertBasis Ω ℂ ℋ) {S T : ℋ →L[ℂ] ℋ} (h : ∀ x, S (b x) = T (b x)) :
    S = T := by
  refine ContinuousLinearMap.ext_on (s := Set.range b)
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span) ?_
  rintro _ ⟨x, rfl⟩
  exact h x

omit [CompleteSpace ℋ] in
/-- A vector orthogonal to all basis vectors is zero. -/
theorem eq_zero_of_inner_basis {ψ : ℋ} (h : ∀ x, ⟪b x, ψ⟫_ℂ = 0) : ψ = 0 := by
  have h1 : ψ ∈ (Submodule.span ℂ (Set.range b)).topologicalClosureᗮ := by
    rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨x, rfl⟩
      exact h x
    · exact inner_zero_left _
    · intro u v _ _ hu hv
      rw [inner_add_left, hu, hv, add_zero]
    · intro c u _ hu
      rw [inner_smul_left, hu, mul_zero]
  rw [b.dense_span, Submodule.top_orthogonal_eq_bot] at h1
  exact (Submodule.mem_bot ℂ).mp h1

theorem inner_proj (U : Set Ω) (x : Ω) (φ : ℋ) :
    ⟪b x, proj b U φ⟫_ℂ = ⟪proj b U (b x), φ⟫_ℂ :=
  ((proj_isSelfAdjoint U).isSymmetric (b x) φ).symm

open Classical in
theorem proj_mul_proj (U U' : Set Ω) : proj b U * proj b U' = proj b (U ∩ U') := by
  refine ext_basis b fun x ↦ ?_
  rw [mul_apply_eq_comp]
  by_cases h' : x ∈ U'
  · rw [proj_apply_mem h']
    by_cases h : x ∈ U
    · rw [proj_apply_mem h, proj_apply_mem (U := U ∩ U') ⟨h, h'⟩]
    · rw [proj_apply_notMem h, proj_apply_notMem (U := U ∩ U') fun hh ↦ h hh.1]
  · rw [proj_apply_notMem h', map_zero, proj_apply_notMem (U := U ∩ U') fun hh ↦ h' hh.2]

theorem proj_mul_proj_of_disjoint (h : Disjoint U U') : proj b U * proj b U' = 0 := by
  refine ext_basis b fun x ↦ ?_
  rw [mul_apply_eq_comp, zero_apply]
  by_cases h' : x ∈ U'
  · rw [proj_apply_mem h', proj_apply_notMem fun hh ↦ Set.disjoint_left.mp h hh h']
  · rw [proj_apply_notMem h', map_zero]

theorem proj_mul_proj_of_subset (h : U' ⊆ U) : proj b U * proj b U' = proj b U' := by
  rw [proj_mul_proj, Set.inter_eq_self_of_subset_right h]

theorem proj_add_proj (h : Disjoint U U') : proj b U + proj b U' = proj b (U ∪ U') := by
  refine ext_basis b fun x ↦ ?_
  rw [add_apply]
  by_cases h1 : x ∈ U
  · have h2 : x ∉ U' := fun hh ↦ Set.disjoint_left.mp h h1 hh
    rw [proj_apply_mem h1, proj_apply_notMem h2, add_zero, proj_apply_mem (U := U ∪ U') (Or.inl h1)]
  · by_cases h2 : x ∈ U'
    · rw [proj_apply_notMem h1, proj_apply_mem h2, zero_add, proj_apply_mem (U := U ∪ U') (Or.inr h2)]
    · rw [proj_apply_notMem h1, proj_apply_notMem h2, add_zero,
        proj_apply_notMem (U := U ∪ U') fun hh ↦ hh.elim h1 h2]

theorem proj_univ : proj b (Set.univ : Set Ω) = 1 :=
  ext_basis b fun x ↦ by rw [proj_apply_mem (Set.mem_univ x), one_apply_eq_self]

theorem proj_empty : proj b (∅ : Set Ω) = 0 :=
  ext_basis b fun x ↦ by
    rw [proj_apply_notMem (Set.notMem_empty x), zero_apply]

theorem proj_compl (U : Set Ω) : proj b Uᶜ = 1 - proj b U := by
  rw [eq_sub_iff_add_eq, add_comm, proj_add_proj disjoint_compl_right, Set.union_compl_self,
    proj_univ]

/-- A block of `T` vanishes if all its entries vanish. -/
theorem proj_mul_mul_proj_eq_zero {T : ℋ →L[ℂ] ℋ}
    (h : ∀ x ∈ U, ∀ y ∈ U', ⟪b x, T (b y)⟫_ℂ = 0) : proj b U * T * proj b U' = 0 := by
  refine ext_basis b fun y ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, zero_apply]
  by_cases hy : y ∈ U'
  · rw [proj_apply_mem hy]
    refine eq_zero_of_inner_basis (b := b) fun x ↦ ?_
    rw [inner_proj]
    by_cases hx : x ∈ U
    · rw [proj_apply_mem hx]
      exact h x hx y hy
    · rw [proj_apply_notMem hx, inner_zero_left]
  · rw [proj_apply_notMem hy, map_zero, map_zero]

/-- `D` commutes with `proj b U` if no entry of `D` joins `U` with its complement. -/
theorem proj_comm {D : ℋ →L[ℂ] ℋ} (h : ∀ x y, ⟪b x, D (b y)⟫_ℂ ≠ 0 → (x ∈ U ↔ y ∈ U)) :
    proj b U * D = D * proj b U := by
  have h1 : proj b U * D * proj b Uᶜ = 0 := proj_mul_mul_proj_eq_zero fun x hx y hy ↦ by
    by_contra hne
    exact hy ((h x y hne).mp hx)
  have h2 : proj b Uᶜ * D * proj b U = 0 := proj_mul_mul_proj_eq_zero fun x hx y hy ↦ by
    by_contra hne
    exact hx ((h x y hne).mpr hy)
  rw [proj_compl] at h1 h2
  have e1 : proj b U * D = proj b U * D * proj b U := by
    have : proj b U * D * (1 - proj b U) = proj b U * D - proj b U * D * proj b U := by
      rw [mul_sub, mul_one]
    rw [this, sub_eq_zero] at h1
    exact h1
  have e2 : D * proj b U = proj b U * D * proj b U := by
    have : (1 - proj b U) * D * proj b U = D * proj b U - proj b U * D * proj b U := by
      rw [sub_mul, sub_mul, one_mul]
    rw [this, sub_eq_zero] at h2
    exact h2
  rw [e1, e2]

/-- The sum of the projections onto pairwise disjoint sets of labels. -/
theorem blk_proj (R : ℕ → Set Ω) (hR : ∀ i j, i ≠ j → Disjoint (R i) (R j)) (s : Finset ℕ) :
    blk (fun m ↦ proj b (R m)) s = proj b (⋃ m ∈ s, R m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [blk, Finset.sum_empty, Finset.notMem_empty, Set.iUnion_of_empty,
      Set.iUnion_empty]
    exact proj_empty.symm
  | insert a s ha ih =>
    rw [blk, Finset.sum_insert ha, Finset.set_biUnion_insert]
    rw [blk] at ih
    rw [ih]
    refine proj_add_proj ?_
    rw [Set.disjoint_iUnion₂_right]
    intro i hi
    exact hR a i (fun e ↦ ha (e ▸ hi))

theorem isOrthIdem_proj (R : ℕ → Set Ω) (hR : ∀ i j, i ≠ j → Disjoint (R i) (R j)) :
    IsOrthIdem (fun m ↦ proj b (R m)) :=
  ⟨fun i ↦ proj_idem (R i), fun i j hij ↦ proj_mul_proj_of_disjoint (hR i j hij)⟩

/-- A diagonal entry is bounded by the norm of the compression to a set that contains the
label. -/
theorem norm_entry_le (hx : x ∈ U) (X : ℋ →L[ℂ] ℋ) :
    ‖⟪b x, X (b x)⟫_ℂ‖ ≤ ‖sandwich (proj b U) X‖ := by
  have e : ⟪b x, X (b x)⟫_ℂ = ⟪b x, sandwich (proj b U) X (b x)⟫_ℂ := by
    rw [sandwich_apply, mul_apply_eq_comp, mul_apply_eq_comp, inner_proj, proj_apply_mem hx]
  have hb : ‖b x‖ = 1 := b.orthonormal.1 x
  rw [e]
  calc ‖⟪b x, sandwich (proj b U) X (b x)⟫_ℂ‖ ≤ ‖b x‖ * ‖sandwich (proj b U) X (b x)‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖b x‖ * (‖sandwich (proj b U) X‖ * ‖b x‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖sandwich (proj b U) X‖ := by rw [hb, one_mul, mul_one]

/-- An entry of a self-adjoint operator vanishes together with the transposed entry. -/
theorem entry_symm {T : ℋ →L[ℂ] ℋ} (hT : IsSelfAdjoint T) {x y : Ω}
    (h : ⟪b x, T (b y)⟫_ℂ ≠ 0) : ⟪b y, T (b x)⟫_ℂ ≠ 0 := by
  intro h0
  apply h
  have h1 : ⟪T (b x), b y⟫_ℂ = ⟪b x, T (b y)⟫_ℂ := hT.isSymmetric (b x) (b y)
  rw [← h1, ← inner_conj_symm, h0, map_zero]

end WTruncation
