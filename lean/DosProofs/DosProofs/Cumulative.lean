import DosProofs.RecTrace
import DosProofs.LError
import DosProofs.ChebyshevApprox
import WTruncation.Sharp

/-!
# Theorem 2.16: the accumulated error as one statement

This file joins the `W`-truncation lemma of the library `WTruncation` with the model of
`DosProofs`.

* `setProj_eq_proj`, `cfc_gaussC_eq`, `zeta_eq`: the projections, the Gaussian and the shifted
  momenta of the two libraries agree.
-/

namespace DosProofs

open Complex Finset

section Bridge

variable {X : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The projection onto the labels in `U` of `DosProofs` is the one of `WTruncation`. -/
theorem setProj_eq_proj (b : HilbertBasis X ℂ H) (U : Set X) :
    setProj b U = WTruncation.proj b U := by
  refine ext_of_entries b fun x y ↦ ?_
  rw [setProj_apply]
  by_cases hy : y ∈ U
  · simp only [hy, ↓reduceIte, WTruncation.proj_apply_mem hy]
  · simp only [hy, ↓reduceIte, WTruncation.proj_apply_notMem hy]

/-- The complex Gaussian of `WTruncation` and the real Gaussian give the same operator. -/
theorem cfc_gaussC_eq {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (ε E : ℝ) :
    cfc (WTruncation.gaussC ε E) T = cfc (fun x : ℝ ↦ gauss ε (E - x)) T := by
  rw [cfc_real_eq_complex (fun x : ℝ ↦ gauss ε (E - x)) hT]
  refine cfc_congr fun z hz ↦ ?_
  have hre : z = (z.re : ℂ) := (hT.mem_spectrum_eq_re hz)
  rw [hre]
  simp only [WTruncation.gaussC, gauss, ofReal_re]
  push_cast
  rfl

end Bridge

section Zeta

variable {ι A : Type*} [Fintype ι]

theorem zeta_eq (θ : ι → ℝ) (q Kt : ℂ) (x : Label ι A) :
    WTruncation.zeta θ q Kt (fun x : Label ι A ↦ x.lay) (fun x ↦ x.G) x = zeta θ q Kt x := rfl

end Zeta

section Split

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The entries of the intralayer part of (2.35): the entries between labels of one layer. -/
noncomputable def RModel.entryIntra (M : RModel ι A) (q : ℂ) (x y : M.Lab) : ℂ :=
  if x.1.lay = y.1.lay then M.entry q x.1 y.1 else 0

/-- The entries of the interlayer part of (2.35): the entries between labels of two layers. -/
noncomputable def RModel.entryInter (M : RModel ι A) (q : ℂ) (x y : M.Lab) : ℂ :=
  if x.1.lay = y.1.lay then 0 else M.entry q x.1 y.1

theorem RModel.schur_part (M : RModel ι A) (q : ℂ) (a : M.Lab → M.Lab → ℂ)
    (ha : ∀ x y, ‖a x y‖ ≤ ‖M.entry q x.1 y.1‖) : SchurBound a M.CH := by
  refine ⟨fun x s ↦ ?_, fun y s ↦ ?_⟩
  · exact (Finset.sum_le_sum fun y _ ↦ ha x y).trans ((M.schurBound q).1 x s)
  · exact (Finset.sum_le_sum fun x _ ↦ ha x y).trans ((M.schurBound q).2 y s)

theorem RModel.schur_intra (M : RModel ι A) (q : ℂ) : SchurBound (M.entryIntra q) M.CH :=
  M.schur_part q _ fun x y ↦ by
    unfold entryIntra; split_ifs <;> simp

theorem RModel.schur_inter (M : RModel ι A) (q : ℂ) : SchurBound (M.entryInter q) M.CH :=
  M.schur_part q _ fun x y ↦ by
    unfold entryInter; split_ifs <;> simp

/-- The intralayer part `D` of `Ĥ_q`. -/
noncomputable def RModel.Hintra (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (q : ℂ) :
    H →L[ℂ] H :=
  opOfEntries b (M.entryIntra q)

/-- The interlayer part `V = Ĥ_{inter,q}` of `Ĥ_q`. -/
noncomputable def RModel.Hinter (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (q : ℂ) :
    H →L[ℂ] H :=
  opOfEntries b (M.entryInter q)

omit [CompleteSpace H] in
theorem RModel.Hintra_entry (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (q : ℂ) (x y : M.Lab) :
    inner ℂ (b x) (M.Hintra b q (b y)) = M.entryIntra q x y :=
  opOfEntries_entry b M.CH_nonneg (M.schur_intra q) x y

omit [CompleteSpace H] in
theorem RModel.Hinter_entry (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (q : ℂ) (x y : M.Lab) :
    inner ℂ (b x) (M.Hinter b q (b y)) = M.entryInter q x y :=
  opOfEntries_entry b M.CH_nonneg (M.schur_inter q) x y

omit [CompleteSpace H] in
theorem RModel.norm_Hinter_le (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (q : ℂ) :
    ‖M.Hinter b q‖ ≤ M.CH :=
  norm_opOfEntries_le b M.CH_nonneg (M.schur_inter q)

theorem RModel.isSelfAdjoint_Hintra (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (q : ℂ) :
    IsSelfAdjoint (M.Hintra b q) :=
  isSelfAdjoint_opOfEntries b M.CH_nonneg (M.schur_intra q) fun x y ↦ by
    unfold entryIntra
    rw [M.entry_herm q x y]
    by_cases h : x.1.lay = y.1.lay
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h, map_zero]

theorem RModel.isSelfAdjoint_Hinter (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (q : ℂ) :
    IsSelfAdjoint (M.Hinter b q) :=
  isSelfAdjoint_opOfEntries b M.CH_nonneg (M.schur_inter q) fun x y ↦ by
    unfold entryInter
    rw [M.entry_herm q x y]
    by_cases h : x.1.lay = y.1.lay
    · rw [if_pos h.symm, if_pos h, map_zero]
    · rw [if_neg (Ne.symm h), if_neg h]

omit [CompleteSpace H] in
/-- `Ĥ_q = D + V`. -/
theorem RModel.Hhat_eq_add (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (q : ℂ) :
    M.Hhat b q = M.Hintra b q + M.Hinter b q := by
  refine ext_of_entries b fun x y ↦ ?_
  rw [ContinuousLinearMap.add_apply, inner_add_right, M.Hhat_entry, M.Hintra_entry,
    M.Hinter_entry]
  unfold entryIntra entryInter
  split_ifs <;> simp

/-- `‖Ĥ_inter‖₂ = sup_q ‖Ĥ_{inter,q}‖₂`. -/
noncomputable def RModel.normInter (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) : ℝ :=
  ⨆ q, ‖M.Hinter b q‖

omit [CompleteSpace H] in
theorem RModel.norm_Hinter_le_normInter (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (q : ℂ) :
    ‖M.Hinter b q‖ ≤ M.normInter b :=
  le_ciSup (f := fun q ↦ ‖M.Hinter b q‖) ⟨M.CH, by
    rintro _ ⟨q', rfl⟩
    exact M.norm_Hinter_le b q'⟩ q

end Split

section Layer

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The layers are the rotations `ℛ_t^* = Rot(θ_t) ℛ^*` of one reciprocal lattice with basis
`B₁, B₂`. -/
def TBData.Twisted (D : TBData ι A) (θ : ι → ℝ) (B₁ B₂ : ℂ) : Prop :=
  ∀ t, D.b₁ t = WTruncation.rot (θ t) B₁ ∧ D.b₂ t = WTruncation.rot (θ t) B₂

omit [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] in
theorem TBData.mem_layerSet (D : TBData ι A) {θ : ι → ℝ} {B₁ B₂ : ℂ} (hθ : D.Twisted θ B₁ B₂)
    (t : ι) {z : ℂ} (hz : z ∈ (ptHom (D.b₁ t) (D.b₂ t)).range) :
    z ∈ WTruncation.layerSet θ (WTruncation.hexLattice B₁ B₂ : Set ℂ) t := by
  obtain ⟨n, rfl⟩ := hz
  refine ⟨(n.1 : ℂ) * B₁ + (n.2 : ℂ) * B₂, ⟨n.1, n.2, rfl⟩, ?_⟩
  show WTruncation.rot (θ t) _ = pt (D.b₁ t) (D.b₂ t) n
  rw [(hθ t).1, (hθ t).2]
  simp only [WTruncation.rot, pt]
  ring

omit [DecidableEq A] in
/-- **The structure hypotheses of the `W`-truncation lemma hold for `Ĥ_q^τ`.** For the
truncated data (2.52)–(2.53) (cutoff function `g` vanishing for `‖ξ‖ ≥ r`), the intralayer
part `D` and the interlayer part `V` of `Ĥ_q^τ` satisfy `IsLayerOperator` with the hexagonal
lattice of `B₁, B₂`, its `K`-points, the ring step `s` (an upper bound of
`2 |sin((θ_i - θ_k)/2)|` over the pairs of layers joined by a nonzero `ĥ`) and
`h = ‖Ĥ_inter^τ‖₂`. -/
theorem TBData.isLayerOperator (D : TBData ι A) {θ : ι → ℝ} {B₁ B₂ : ℂ}
    (hθ : D.Twisted θ B₁ B₂) (r : ℝ) (g : ℂ → ℝ) (hg : ∀ ξ, 0 ≤ g ξ ∧ g ξ ≤ 1)
    (hg0 : ∀ ξ, r ≤ ‖ξ‖ → g ξ = 0) {s : ℝ}
    (hang : ∀ i α k β ξ, i ≠ k → D.hhat i α k β ξ ≠ 0 →
      2 * |Real.sin ((θ i - θ k) / 2)| ≤ s)
    (b : HilbertBasis (D.trunc r g hg).toRModel.Lab ℂ H) (q : ℂ) :
    WTruncation.IsLayerOperator b ((D.trunc r g hg).toRModel.Hintra b q)
      ((D.trunc r g hg).toRModel.Hinter b q) θ q (fun x ↦ x.1.lay) (fun x ↦ x.1.G)
      (WTruncation.hexLattice B₁ B₂) (WTruncation.hexK B₁ B₂) r s
      ((D.trunc r g hg).toRModel.normInter b) := by
  classical
  refine ⟨(D.trunc r g hg).toRModel.isSelfAdjoint_Hintra b q,
    (D.trunc r g hg).toRModel.isSelfAdjoint_Hinter b q,
    (D.trunc r g hg).toRModel.norm_Hinter_le_normInter b q,
    fun x t ↦ D.mem_layerSet hθ t (x.2.1 t), fun x ↦ x.2.2,
    WTruncation.hexK_add_mem B₁ B₂, ?_, ?_, ?_⟩
  · intro x y hxy
    rw [RModel.Hintra_entry] at hxy
    unfold RModel.entryIntra at hxy
    by_cases h1 : x.1.lay = y.1.lay
    · rw [if_pos h1] at hxy
      refine ⟨h1, ?_⟩
      by_contra h2
      apply hxy
      unfold Hopping.entry
      rw [if_pos h1, if_neg h2]
    · rw [if_neg h1] at hxy
      exact absurd rfl hxy
  · intro x y hxy
    rw [RModel.Hinter_entry] at hxy
    unfold RModel.entryInter at hxy
    by_cases h1 : x.1.lay = y.1.lay
    · rw [if_pos h1] at hxy
      exact absurd rfl hxy
    rw [if_neg h1] at hxy
    unfold Hopping.entry at hxy
    rw [if_neg h1] at hxy
    by_cases h2 : ∀ t, t ≠ x.1.lay → t ≠ y.1.lay → y.1.G t = x.1.G t
    · rw [if_pos h2] at hxy
      refine ⟨h1, h2, ?_⟩
      by_contra h3
      push Not at h3
      apply hxy
      have e : q + y.1.G x.1.lay + ∑ t, x.1.G t
          = WTruncation.mom q (fun x : (D.trunc r g hg).toRModel.Lab ↦ x.1.G) x
            + y.1.G x.1.lay := by
        unfold WTruncation.mom; ring
      have h4 := D.trunc_inter_supp r g hg hg0 x.1.lay x.1.orb y.1.lay y.1.orb
        (q + y.1.G x.1.lay + ∑ t, x.1.G t) (by rw [e]; exact h3.le)
      rw [h4, mul_zero]
    · rw [if_neg h2] at hxy
      exact absurd rfl hxy
  · intro x y hxy
    rw [RModel.Hinter_entry] at hxy
    unfold RModel.entryInter at hxy
    by_cases h1 : x.1.lay = y.1.lay
    · rw [if_pos h1] at hxy
      exact absurd rfl hxy
    rw [if_neg h1] at hxy
    unfold Hopping.entry at hxy
    rw [if_neg h1] at hxy
    by_cases h2 : ∀ t, t ≠ x.1.lay → t ≠ y.1.lay → y.1.G t = x.1.G t
    · rw [if_pos h2] at hxy
      refine hang _ x.1.orb _ y.1.orb (q + y.1.G x.1.lay + ∑ t, x.1.G t) h1 fun h0 ↦ hxy ?_
      show _ * ((g _ : ℂ) * D.hhat _ _ _ _ _) = 0
      rw [h0, mul_zero, mul_zero]
    · rw [if_neg h2] at hxy
      exact absurd rfl hxy

/-- The labels of the site `(l, g)`: `(g, lα)`, `α ∈ 𝒜`, if `g` is a label vector of layer `l`,
and none otherwise. -/
noncomputable def RModel.site (M : RModel ι A) (l : ι) (g : ι → ℂ) : Finset M.Lab := by
  classical
  exact if hv : (∀ t, g t ∈ M.Λ t) ∧ g l = 0 then
    Finset.univ.map ⟨fun α ↦ ⟨⟨l, g, α⟩, hv⟩, fun α β h ↦ by
      have := congrArg (fun x : M.Lab ↦ x.1.orb) h
      exact this⟩
  else ∅

omit [DecidableEq ι] [DecidableEq A] in
theorem RModel.mem_site (M : RModel ι A) (l : ι) (g : ι → ℂ) (x : M.Lab) :
    x ∈ M.site l g ↔ x.1.lay = l ∧ x.1.G = g := by
  classical
  unfold RModel.site
  constructor
  · intro hx
    split_ifs at hx with hv
    · obtain ⟨α, -, rfl⟩ := Finset.mem_map.mp hx
      exact ⟨rfl, rfl⟩
    · exact absurd hx (Finset.notMem_empty x)
  · rintro ⟨h1, h2⟩
    have hv : (∀ t, g t ∈ M.Λ t) ∧ g l = 0 := by
      rw [← h1, ← h2]; exact x.2
    rw [dif_pos hv]
    refine Finset.mem_map.mpr ⟨x.1.orb, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    show (⟨l, g, x.1.orb⟩ : Label ι A) = x.1
    exact Label.ext' h1.symm h2.symm rfl

omit [CompleteSpace H] in
open Classical in
/-- The block of the intralayer part at a site is the matrix `σ_l(p)`, `p = q + ∑_t g_t`, up to
reindexing; so its spectrum is contained in the spectrum of that matrix. -/
theorem RModel.spectrum_block_subset (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (q : ℂ)
    (l : ι) (g : ι → ℂ) :
    spectrum ℂ (WTruncation.blockMatrix b (M.Hintra b q) (M.site l g))
      ⊆ spectrum ℂ (Matrix.of fun α β : A ↦ M.intra l α β (q + ∑ t, g t)) := by
  classical
  by_cases hv : (∀ t, g t ∈ M.Λ t) ∧ g l = 0
  · let f : A → M.site l g := fun α ↦ ⟨⟨⟨l, g, α⟩, hv⟩, (M.mem_site l g _).mpr ⟨rfl, rfl⟩⟩
    have hf : Function.Bijective f := by
      refine ⟨fun α β h ↦ ?_, fun x ↦ ?_⟩
      · have := congrArg (fun x : M.site l g ↦ x.1.1.orb) h
        exact this
      · obtain ⟨h1, h2⟩ := (M.mem_site l g x.1).mp x.2
        refine ⟨x.1.1.orb, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        exact Label.ext' h1.symm h2.symm rfl
    let e := Equiv.ofBijective f hf
    have horb : ∀ x : M.site l g, (e.symm x) = x.1.1.orb := by
      intro x
      have h := e.apply_symm_apply x
      have := congrArg (fun x : M.site l g ↦ x.1.1.orb) h
      exact this
    have hblock : WTruncation.blockMatrix b (M.Hintra b q) (M.site l g)
        = Matrix.reindexAlgEquiv ℂ ℂ e
          (Matrix.of fun α β : A ↦ M.intra l α β (q + ∑ t, g t)) := by
      ext x y
      obtain ⟨hx1, hx2⟩ := (M.mem_site l g x.1).mp x.2
      obtain ⟨hy1, hy2⟩ := (M.mem_site l g y.1).mp y.2
      rw [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.of_apply, horb, horb]
      show inner ℂ (b x.1) (M.Hintra b q (b y.1)) = _
      rw [M.Hintra_entry]
      unfold RModel.entryIntra Hopping.entry
      rw [if_pos (hx1.trans hy1.symm), if_pos (hx1.trans hy1.symm), if_pos (hx2.trans hy2.symm),
        hx1, hx2]
    rw [hblock, AlgEquiv.spectrum_eq]
  · intro z hz
    exfalso
    have hempty : M.site l g = ∅ := by
      unfold RModel.site; rw [dif_neg hv]
    have : IsEmpty (M.site l g) := by
      rw [hempty]; exact Finset.isEmpty_coe_sort.mpr rfl
    exact (spectrum.mem_iff.mp hz) (isUnit_of_subsingleton _)

open Classical in
/-- **(H1) for `Ĥ_q^τ`.** If the eigenvalues `σ_l(p)` of the intralayer matrices of the truncated
data have distance at least `η` from `Σ` at every momentum `p` at Dirac distance at least `W₀`,
then for `E ∈ Σ` the block of the intralayer part at every site at Dirac distance at least `W₀`
satisfies `‖(E - D) φ‖ ≥ η ‖φ‖`. -/
theorem TBData.site_gap (D : TBData ι A) {θ : ι → ℝ} {B₁ B₂ : ℂ}
    (hθ : D.Twisted θ B₁ B₂) (r : ℝ) (g : ℂ → ℝ) (hg : ∀ ξ, 0 ≤ g ξ ∧ g ξ ≤ 1)
    (hg0 : ∀ ξ, r ≤ ‖ξ‖ → g ξ = 0) {s : ℝ}
    (hang : ∀ i α k β ξ, i ≠ k → D.hhat i α k β ξ ≠ 0 →
      2 * |Real.sin ((θ i - θ k) / 2)| ≤ s)
    (b : HilbertBasis (D.trunc r g hg).toRModel.Lab ℂ H) (q : ℂ) {Ewin : Set ℝ} {E : ℝ}
    (hE : E ∈ Ewin) {η W₀ : ℝ} (hη : 0 < η)
    (hH1 : ∀ (l : ι) (p : ℂ),
      W₀ ≤ Metric.infDist p (WTruncation.layerSet θ (WTruncation.hexK B₁ B₂) l) →
        ∀ z ∈ spectrum ℂ (Matrix.of fun α β : A ↦ (D.trunc r g hg).intra l α β p),
          ∀ E' ∈ Ewin, η ≤ ‖(E' : ℂ) - z‖)
    (l : ι) (g' : ι → ℂ)
    (hlg : W₀ ≤ Metric.infDist (q + ∑ t, g' t)
      (WTruncation.layerSet θ (WTruncation.hexK B₁ B₂) l))
    (φ : H) (hφ : WTruncation.proj b {x | x.1.lay = l ∧ x.1.G = g'} φ = φ) :
    η * ‖φ‖ ≤ ‖(E : ℂ) • φ - (D.trunc r g hg).toRModel.Hintra b q φ‖ := by
  classical
  exact WTruncation.site_blocks_of_spectrum (D.isLayerOperator hθ r g hg hg0 hang b q) hη
    (fun l g' ↦ (D.trunc r g hg).toRModel.site l g')
    (fun l g' x ↦ (D.trunc r g hg).toRModel.mem_site l g' x)
    (fun l g' hlg z hz ↦ hH1 l _ hlg z
      ((D.trunc r g hg).toRModel.spectrum_block_subset b q l g' hz) E hE) l g' hlg φ hφ

end Layer

section Grid

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

/-- The index set of `𝒯_N`: the triples `(j, α, (k₁, k₂))`, `0 ≤ k₁, k₂ < N`. -/
def gridIdx (ι A : Type*) [Fintype ι] [Fintype A] (N : ℕ) : Finset (ι × A × ℕ × ℕ) :=
  (univ : Finset ι) ×ˢ ((univ : Finset A) ×ˢ (range N ×ˢ range N))

/-- The grid point `q = (k₁/N) b₁ + (k₂/N) b₂ ∈ 𝔖_j(N)`. -/
noncomputable def TBData.gridPt (D : TBData ι A) (N : ℕ) (i : ι × A × ℕ × ℕ) : ℂ :=
  (((i.2.2.1 : ℝ) / N : ℝ) : ℂ) * D.b₁ i.1 + (((i.2.2.2 : ℝ) / N : ℝ) : ℂ) * D.b₂ i.1

/-- The weight `ν^* |Γ_j^*| / N²` of `𝒯_N`. -/
noncomputable def TBData.gridWt (D : TBData ι A) (N : ℕ) (i : ι × A × ℕ × ℕ) : ℝ :=
  D.nuStar * D.cellVol i.1 / (N : ℝ) ^ 2

omit [DecidableEq ι] in
theorem TBData.gridWt_nonneg (D : TBData ι A) (N : ℕ) (i : ι × A × ℕ × ℕ) :
    0 ≤ D.gridWt N i :=
  div_nonneg (mul_nonneg D.nuStar_nonneg (D.cellVol_nonneg _)) (sq_nonneg _)

omit [DecidableEq ι] in
theorem TBData.sum_gridWt_le (D : TBData ι A) {N : ℕ} (hN : N ≠ 0) :
    ∑ i ∈ gridIdx ι A N, D.gridWt N i ≤ 1 := by
  have hN2 : ((N : ℝ) ^ 2) ≠ 0 := by positivity
  have e : ∑ i ∈ gridIdx ι A N, D.gridWt N i
      = ∑ j, Fintype.card A * (D.nuStar * D.cellVol j) := by
    unfold gridIdx gridWt
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_range,
      Finset.card_univ]
    push_cast
    field_simp
  rw [e]
  exact D.sum_weights_le_one

omit [DecidableEq ι] in
/-- `𝒯_N` as a weighted sum over the grid. -/
theorem TBData.calTN_eq_grid (D : TBData ι A) (g : ι → A → ℂ → ℂ) (N : ℕ) :
    D.calTN g N = ∑ i ∈ gridIdx ι A N, (D.gridWt N i : ℂ) * g i.1 i.2.1 (D.gridPt N i) := by
  rw [D.calTN_eq]
  unfold gridIdx
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  unfold TBData.gridWt TBData.gridPt
  push_cast
  ring

/-- The valley point of the grid point `q` of layer `j` (`φ = θ_j`): the point `K` or `K'` of
the unrotated lattice whose rotation is closest to `q`. -/
noncomputable def Ksel (B₁ B₂ : ℂ) (φ : ℝ) (q : ℂ) : ℂ :=
  if ‖q - WTruncation.rot φ ((2 * B₁ + B₂) / 3)‖ ≤ ‖q - WTruncation.rot φ ((B₁ + 2 * B₂) / 3)‖
  then (2 * B₁ + B₂) / 3 else (B₁ + 2 * B₂) / 3

/-- `q ∈ B_W(K_j) ∪ B_W(K_j')`. -/
def InBall (B₁ B₂ : ℂ) (φ W : ℝ) (q : ℂ) : Prop :=
  ‖q - WTruncation.rot φ ((2 * B₁ + B₂) / 3)‖ < W ∨ ‖q - WTruncation.rot φ ((B₁ + 2 * B₂) / 3)‖ < W

theorem Ksel_mem (B₁ B₂ : ℂ) (φ : ℝ) (q : ℂ) :
    Ksel B₁ B₂ φ q = (2 * B₁ + B₂) / 3 ∨ Ksel B₁ B₂ φ q = (B₁ + 2 * B₂) / 3 := by
  unfold Ksel; split_ifs <;> simp

theorem Ksel_min (B₁ B₂ : ℂ) (φ : ℝ) (q : ℂ) :
    ‖q - WTruncation.rot φ (Ksel B₁ B₂ φ q)‖ ≤ ‖q - WTruncation.rot φ ((2 * B₁ + B₂) / 3)‖ ∧
      ‖q - WTruncation.rot φ (Ksel B₁ B₂ φ q)‖ ≤ ‖q - WTruncation.rot φ ((B₁ + 2 * B₂) / 3)‖ := by
  unfold Ksel
  split_ifs with h
  · exact ⟨le_rfl, h⟩
  · exact ⟨(not_le.mp h).le, le_rfl⟩

theorem inBall_iff (B₁ B₂ : ℂ) (φ W : ℝ) (q : ℂ) :
    InBall B₁ B₂ φ W q ↔ ‖q - WTruncation.rot φ (Ksel B₁ B₂ φ q)‖ < W := by
  obtain ⟨h1, h2⟩ := Ksel_min B₁ B₂ φ q
  constructor
  · rintro (h | h)
    · exact h1.trans_lt h
    · exact h2.trans_lt h
  · intro h
    rcases Ksel_mem B₁ B₂ φ q with e | e <;> rw [e] at h
    · exact Or.inl h
    · exact Or.inr h

open Classical in
/-- **The functional `𝒯_N^W`** of (2.62)–(2.64): the weights `ν^* |Γ_j^*| / N²` at the grid
points `q ∈ 𝔖_j(N, W) = 𝔖_j(N) ∩ (B_W(K_j) ∪ B_W(K_j'))`. The value `F j α K̃ q` is the entry at
`(0, jα)`; `K̃` (the point of the unrotated lattice whose rotation is closest to `q`) fixes the
common valley of the window. -/
noncomputable def TBData.calTNW (D : TBData ι A) (θ : ι → ℝ) (B₁ B₂ : ℂ) (W : ℝ) (N : ℕ)
    (F : ι → A → ℂ → ℂ → ℂ) : ℂ :=
  ∑ i ∈ gridIdx ι A N with InBall B₁ B₂ (θ i.1) W (D.gridPt N i),
    (D.gridWt N i : ℂ) * F i.1 i.2.1 (Ksel B₁ B₂ (θ i.1) (D.gridPt N i)) (D.gridPt N i)

omit [Fintype ι] [DecidableEq ι] [Fintype A] in
theorem TBData.gridPt_rot (D : TBData ι A) {θ : ι → ℝ} {B₁ B₂ : ℂ} (hθ : D.Twisted θ B₁ B₂)
    (N : ℕ) (i : ι × A × ℕ × ℕ) :
    D.gridPt N i = WTruncation.rot (θ i.1)
      ((((i.2.2.1 : ℝ) / N : ℝ) : ℂ) * B₁ + (((i.2.2.2 : ℝ) / N : ℝ) : ℂ) * B₂) := by
  unfold TBData.gridPt
  rw [(hθ i.1).1, (hθ i.1).2]
  simp only [WTruncation.rot]
  ring

end Grid

section StepW

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [Fintype A] [DecidableEq A] in
theorem RModel.HW_eq_proj (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (θ : ι → ℝ) (Kt : ℂ)
    (W : ℝ) (q : ℂ) :
    M.HW b θ Kt W q
      = WTruncation.proj b {x : M.Lab |
          ‖WTruncation.zeta θ q Kt (fun x : M.Lab ↦ x.1.lay) (fun x ↦ x.1.G) x‖ < W}
        * M.Hhat b q
        * WTruncation.proj b {x : M.Lab |
          ‖WTruncation.zeta θ q Kt (fun x : M.Lab ↦ x.1.lay) (fun x ↦ x.1.G) x‖ < W} := by
  unfold RModel.HW
  rw [setProj_eq_proj]
  rfl

omit [Fintype A] [DecidableEq ι] [DecidableEq A] in
theorem RModel.zeta_zeroLab (M : RModel ι A) (θ : ι → ℝ) (q Kt : ℂ) (j : ι) (α : A) :
    WTruncation.zeta θ q Kt (fun x : M.Lab ↦ x.1.lay) (fun x ↦ x.1.G) (M.zeroLab j α)
      = q - WTruncation.rot (θ j) Kt := by
  simp [WTruncation.zeta, RModel.zeroLab, WTruncation.rot_zero]

open Classical in
/-- **Lemma 2.4 on the grid of `𝒯_N`.** For the truncated data, `𝒯_N δ_ε(E - Ĥ_q^τ)` and
`𝒯_N^W δ_ε(E - Ĥ_q^{(τ,W)})` differ by at most
`5 (ε⁻¹ e^{-α²h²/(8ε²)} + h² ε⁻³ (2/(2+α))^{2⌈N_W/2⌉})`, `h = ‖Ĥ_inter^τ‖₂`,
`N_W = ⌊(W - W₀)/(s τ)⌋`, for `E ∈ Σ`, under (H1) for the intralayer matrices `σ_l(p)` and
`0 < ε ≤ h`, `0 < W ≤ ω`. -/
theorem TBData.errorW_grid (D : TBData ι A) {θ : ι → ℝ} {B₁ B₂ : ℂ}
    (hθ : D.Twisted θ B₁ B₂) (hb : ‖B₁‖ = ‖B₂‖) (h12 : (B₁ * (starRingEnd ℂ) B₂).re = -‖B₁‖ ^ 2 / 2)
    (r : ℝ) (g : ℂ → ℝ) (hg : ∀ ξ, 0 ≤ g ξ ∧ g ξ ≤ 1)
    (hg0 : ∀ ξ, r ≤ ‖ξ‖ → g ξ = 0) {s : ℝ}
    (hang : ∀ i α k β ξ, i ≠ k → D.hhat i α k β ξ ≠ 0 →
      2 * |Real.sin ((θ i - θ k) / 2)| ≤ s)
    (b : HilbertBasis (D.trunc r g hg).toRModel.Lab ℂ H) {N : ℕ} (hN : N ≠ 0)
    {Ewin : Set ℝ} {E : ℝ} (hE : E ∈ Ewin) {α ε W W₀ : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hεh : ε ≤ (D.trunc r g hg).toRModel.normInter b) (hs : 0 < s) (hr : 0 < r)
    (hWω : W ≤ ‖(2 * B₁ + B₂) / 3 - (B₁ + 2 * B₂) / 3‖ / 2)
    (hH1 : ∀ (l : ι) (p : ℂ),
      W₀ ≤ Metric.infDist p (WTruncation.layerSet θ (WTruncation.hexK B₁ B₂) l) →
        ∀ z ∈ spectrum ℂ (Matrix.of fun α β : A ↦ (D.trunc r g hg).intra l α β p),
          ∀ E' ∈ Ewin, (2 + α) * (D.trunc r g hg).toRModel.normInter b ≤ ‖(E' : ℂ) - z‖) :
    ‖∑ i ∈ gridIdx ι A N, (D.gridWt N i : ℂ)
          * inner ℂ (b ((D.trunc r g hg).toRModel.zeroLab i.1 i.2.1))
            (cfc (fun x : ℝ ↦ gauss ε (E - x))
              ((D.trunc r g hg).toRModel.Hhat b (D.gridPt N i))
              (b ((D.trunc r g hg).toRModel.zeroLab i.1 i.2.1)))
        - D.calTNW θ B₁ B₂ W N (fun j α Kt q ↦
            inner ℂ (b ((D.trunc r g hg).toRModel.zeroLab j α))
              (cfc (fun x : ℝ ↦ gauss ε (E - x))
                ((D.trunc r g hg).toRModel.HW b θ Kt W q)
                (b ((D.trunc r g hg).toRModel.zeroLab j α))))‖
      ≤ WTruncation.entryBound α ((D.trunc r g hg).toRModel.normInter b) ε
          (WTruncation.ringCount W₀ W (s * r)) := by
  classical
  have hh : 0 < (D.trunc r g hg).toRModel.normInter b := hε.trans_le hεh
  have key := WTruncation.w_truncation_lemma_sharp (b := b) (E := E) (W₀ := W₀) (W := W)
    (gridIdx ι A N) (D.gridWt N) (fun i _ ↦ D.gridWt_nonneg N i) (D.sum_gridWt_le hN)
    (fun i ↦ (D.trunc r g hg).toRModel.Hintra b (D.gridPt N i)) (fun i ↦ (D.trunc r g hg).toRModel.Hinter b (D.gridPt N i))
    (fun i ↦ D.gridPt N i) (fun i ↦ Ksel B₁ B₂ (θ i.1) (D.gridPt N i))
    (fun i ↦ (D.trunc r g hg).toRModel.zeroLab i.1 i.2.1)
    (fun i _ ↦ D.isLayerOperator hθ r g hg hg0 hang b (D.gridPt N i))
    (fun i _ ↦ by
      rcases Ksel_mem B₁ B₂ (θ i.1) (D.gridPt N i) with e | e
      · rw [e]; exact WTruncation.K_mem_hexK B₁ B₂
      · rw [e]; exact WTruncation.K'_mem_hexK B₁ B₂)
    (WTruncation.hexK_sep B₁ B₂ hb h12) hh hε hεh hα hs hr hWω
    (fun i _ l g' hlg φ hφ ↦ D.site_gap hθ r g hg hg0 hang b (D.gridPt N i) hE
      (by positivity) hH1 l g' hlg φ hφ)
    (fun i hi ↦ by
      simp only [gridIdx, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hi
      obtain ⟨hk₁, hk₂⟩ := hi
      have hNpos : (0 : ℝ) < N := by positivity
      exact WTruncation.zero_label_dichotomy B₁ B₂ hb h12 θ (fun x : (D.trunc r g hg).toRModel.Lab ↦ x.1.lay)
        (fun x ↦ x.1.G) ((D.trunc r g hg).toRModel.zeroLab i.1 i.2.1) (fun t ↦ rfl) (D.gridPt N i)
        (Ksel B₁ B₂ (θ i.1) (D.gridPt N i)) (D.gridPt_rot hθ N i)
        (by positivity) ((div_lt_one hNpos).mpr (by exact_mod_cast hk₁)) (by positivity)
        ((div_lt_one hNpos).mpr (by exact_mod_cast hk₂)) hWω (Ksel_min B₁ B₂ _ _))
  have e1 : ∑ i ∈ gridIdx ι A N, (D.gridWt N i : ℂ)
          * inner ℂ (b ((D.trunc r g hg).toRModel.zeroLab i.1 i.2.1))
            (cfc (fun x : ℝ ↦ gauss ε (E - x)) ((D.trunc r g hg).toRModel.Hhat b (D.gridPt N i))
              (b ((D.trunc r g hg).toRModel.zeroLab i.1 i.2.1)))
      = ∑ i ∈ gridIdx ι A N, (D.gridWt N i : ℂ)
          * inner ℂ (b ((D.trunc r g hg).toRModel.zeroLab i.1 i.2.1))
            (cfc (WTruncation.gaussC ε E) ((D.trunc r g hg).toRModel.Hintra b (D.gridPt N i) + (D.trunc r g hg).toRModel.Hinter b (D.gridPt N i))
              (b ((D.trunc r g hg).toRModel.zeroLab i.1 i.2.1))) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← (D.trunc r g hg).toRModel.Hhat_eq_add, cfc_gaussC_eq ((D.trunc r g hg).toRModel.isSelfAdjoint_Hhat b _)]
  have e2 : D.calTNW θ B₁ B₂ W N (fun j α Kt q ↦
            inner ℂ (b ((D.trunc r g hg).toRModel.zeroLab j α))
              (cfc (fun x : ℝ ↦ gauss ε (E - x)) ((D.trunc r g hg).toRModel.HW b θ Kt W q) (b ((D.trunc r g hg).toRModel.zeroLab j α))))
      = ∑ i ∈ gridIdx ι A N with
          ‖WTruncation.zeta θ (D.gridPt N i) (Ksel B₁ B₂ (θ i.1) (D.gridPt N i))
            (fun x : (D.trunc r g hg).toRModel.Lab ↦ x.1.lay) (fun x ↦ x.1.G) ((D.trunc r g hg).toRModel.zeroLab i.1 i.2.1)‖ < W,
          (D.gridWt N i : ℂ) * inner ℂ (b ((D.trunc r g hg).toRModel.zeroLab i.1 i.2.1))
            (cfc (WTruncation.gaussC ε E)
              (WTruncation.proj b {x : (D.trunc r g hg).toRModel.Lab | ‖WTruncation.zeta θ (D.gridPt N i)
                  (Ksel B₁ B₂ (θ i.1) (D.gridPt N i)) (fun x : (D.trunc r g hg).toRModel.Lab ↦ x.1.lay)
                  (fun x ↦ x.1.G) x‖ < W}
                * ((D.trunc r g hg).toRModel.Hintra b (D.gridPt N i) + (D.trunc r g hg).toRModel.Hinter b (D.gridPt N i))
                * WTruncation.proj b {x : (D.trunc r g hg).toRModel.Lab | ‖WTruncation.zeta θ (D.gridPt N i)
                  (Ksel B₁ B₂ (θ i.1) (D.gridPt N i)) (fun x : (D.trunc r g hg).toRModel.Lab ↦ x.1.lay)
                  (fun x ↦ x.1.G) x‖ < W})
              (b ((D.trunc r g hg).toRModel.zeroLab i.1 i.2.1))) := by
    unfold TBData.calTNW
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : InBall B₁ B₂ (θ i.1) W (D.gridPt N i) ↔
        ‖WTruncation.zeta θ (D.gridPt N i) (Ksel B₁ B₂ (θ i.1) (D.gridPt N i))
          (fun x : (D.trunc r g hg).toRModel.Lab ↦ x.1.lay) (fun x ↦ x.1.G)
          ((D.trunc r g hg).toRModel.zeroLab i.1 i.2.1)‖ < W := by
      rw [(D.trunc r g hg).toRModel.zeta_zeroLab, inBall_iff]
    by_cases hin : InBall B₁ B₂ (θ i.1) W (D.gridPt N i)
    · rw [if_pos hin, if_pos (hiff.mp hin), ← (D.trunc r g hg).toRModel.Hhat_eq_add,
        ← (D.trunc r g hg).toRModel.HW_eq_proj,
        cfc_gaussC_eq ((D.trunc r g hg).toRModel.isSelfAdjoint_HW b θ _ W _)]
    · rw [if_neg hin, if_neg (fun h ↦ hin (hiff.mpr h))]
  rw [e1, e2]
  exact key

end StepW

section Cumulative

open Filter Topology

/-- Layers that are rotations of one lattice (`Twisted`) are `Rotated`. -/
theorem TBData.rotated_of_twisted {ι A : Type*} [Nonempty ι] (D : TBData ι A) {θ : ι → ℝ}
    {B₁ B₂ : ℂ} (hθ : D.Twisted θ B₁ B₂) : D.Rotated := by
  obtain ⟨t₀⟩ := ‹Nonempty ι›
  have hu : ∀ t, ‖exp (((θ t - θ t₀ : ℝ) : ℂ) * I)‖ = 1 := fun t ↦ by
    rw [Complex.norm_exp_ofReal_mul_I]
  have hb : ∀ t, D.b₁ t = exp (((θ t - θ t₀ : ℝ) : ℂ) * I) * D.b₁ t₀ ∧
      D.b₂ t = exp (((θ t - θ t₀ : ℝ) : ℂ) * I) * D.b₂ t₀ := fun t ↦ by
    have e : ∀ B : ℂ, exp ((θ t : ℂ) * I) * B
        = exp (((θ t - θ t₀ : ℝ) : ℂ) * I) * (exp ((θ t₀ : ℂ) * I) * B) := fun B ↦ by
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [(hθ t).1, (hθ t).2, (hθ t₀).1, (hθ t₀).2]
    exact ⟨e B₁, e B₂⟩
  refine ⟨t₀, fun t ↦ exp (((θ t - θ t₀ : ℝ) : ℂ) * I), fun t ↦ ⟨hu t, ?_, ?_⟩⟩
  · refine sub_eq_zero.mp (eq_zero_of_dot_eq_zero (D.hB t) ?_ ?_)
    · rw [dot_sub_right, D.dual₁₁, (hb t).1, dot_mul_mul (hu t), D.dual₁₁, sub_self]
    · rw [dot_sub_right, D.dual₂₁, (hb t).2, dot_mul_mul (hu t), D.dual₂₁, sub_self]
  · refine sub_eq_zero.mp (eq_zero_of_dot_eq_zero (D.hB t) ?_ ?_)
    · rw [dot_sub_right, D.dual₁₂, (hb t).1, dot_mul_mul (hu t), D.dual₁₂, sub_self]
    · rw [dot_sub_right, D.dual₂₂, (hb t).2, dot_mul_mul (hu t), D.dual₂₂, sub_self]

theorem norm_sub_le_five {a₀ a₁ a₂ a₃ a₄ a₅ : ℂ} {e₁ e₂ e₃ e₄ e₅ : ℝ} (h₁ : ‖a₀ - a₁‖ ≤ e₁)
    (h₂ : ‖a₁ - a₂‖ ≤ e₂) (h₃ : ‖a₂ - a₃‖ ≤ e₃) (h₄ : ‖a₃ - a₄‖ ≤ e₄) (h₅ : ‖a₄ - a₅‖ ≤ e₅) :
    ‖a₀ - a₅‖ ≤ e₁ + e₂ + e₃ + e₄ + e₅ := by
  have e : a₀ - a₅ = (a₀ - a₁) + (a₁ - a₂) + (a₂ - a₃) + (a₃ - a₄) + (a₄ - a₅) := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ h₅)
  refine (norm_add_le _ _).trans (add_le_add ?_ h₄)
  refine (norm_add_le _ _).trans (add_le_add ?_ h₃)
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open Classical in
/-- **Theorem 2.16 (accumulated error).** Let the layers be the rotations by `θ_t` of one
hexagonal reciprocal lattice with basis `B₁, B₂` and let Assumption 2.3 hold for the reciprocal
and the real lattices (`Incomm`, `IncommR`). Then:

* the real space DoS `𝒟_ε(E) = Tr δ_ε(E - H)` and the reciprocal space DoS
  `𝒟̂_ε(E) = Tr δ_ε(E - Ĥ_0)` (limits of the averages over balls) exist and equal
  `𝒟̂_ε(E) = 𝒯 δ_ε(E - Ĥ)`, which is real (Corollary 2.1);
* `|𝒟̂_ε(E) - 𝒯_N^W δ_ε^P(E, Ĥ_q^{(τ,W,L)})|` is at most the sum of the five terms of
  Lemmas 2.2 (`N`), 2.3 (`τ`), 2.4 (`W`, two terms), 2.5 (`L`) and 2.6 (`P`), with explicit
  constants.

Hypotheses of the terms: `N`: the analytic extension `X` of the transforms `ĥ` (Lemma S2.7)
and `ρ̃ = 2π ρ_g` as in Remark 2.15; `τ`: the cutoff `g` equals `1` for `‖ξ‖ ≤ τ - δ` and `0`
for `‖ξ‖ ≥ τ` (here `τ = r`, `δ = δg`), and the same `τ` cuts the intralayer hopping; `W`: (H1)
for `E ∈ Σ` with `η = (2 + α) ‖Ĥ_inter^τ‖₂`, `0 < ε ≤ ‖Ĥ_inter^τ‖₂`, `W ≤ ω`, the ring step
`s` bounds `2|sin((θ_j - θ_k)/2)|` over the coupled pairs, `N_W = ⌊(W - W₀)/(s τ)⌋`;
`L`: `0 < ε ≤ ε₀ < 1`, `γ_ε = c₀ ln(ε₀⁻¹) ε / ln(ε⁻¹)` with `c₀ = 1/(2(τ + W + K)(C_H + 1))`,
`γ_ε L ≥ 1`; `P`: `σ(s Ĥ_q^{(τ,W,L)}) ⊂ [-1, 1]` for all `q`, `|sE| ≤ 1/2`, `Psε ≥ 1`,
`P²s³ε³ ≤ 1` (here `s = sc`). -/
theorem TBData.cumulative [Nontrivial ι] [Nonempty A] (D : TBData ι A) (R : D.RealData)
    (bs : HilbertBasis (Site ι A) ℂ H) (b : HilbertBasis D.toRModel.Lab ℂ H)
    (hinc : D.Incomm) (hR : D.IncommR) {θ : ι → ℝ} {B₁ B₂ : ℂ}
    (hθ : D.Twisted θ B₁ B₂) (hb : ‖B₁‖ = ‖B₂‖)
    (h12 : (B₁ * (starRingEnd ℂ) B₂).re = -‖B₁‖ ^ 2 / 2) {ε : ℝ} (hε : 0 < ε)
    -- the `N` term
    (X : D.Ext) (hcont : ∀ s α t β, Continuous (D.hhat s α t β)) {ρg : ℝ} (hρg0 : 0 < ρg)
    (h1 : ∀ j, ρg < X.ρm / ‖D.b₁ j‖ / 2) (h1' : ∀ j, 2 * X.CC / (X.ρm / ‖D.b₁ j‖) * ρg ≤ ε)
    (h2 : ∀ j, ρg < X.ρm / ‖D.b₂ j‖ / 2) (h2' : ∀ j, 2 * X.CC / (X.ρm / ‖D.b₂ j‖) * ρg ≤ ε)
    {N : ℕ} (hN : 0 < N)
    -- the `τ` term
    {r δg : ℝ} (hδ : 0 ≤ δg) (hδr : δg < r) (g : ℂ → ℝ) (hg : ∀ ξ, 0 ≤ g ξ ∧ g ξ ≤ 1)
    (hg1 : ∀ ξ, ‖ξ‖ ≤ r - δg → g ξ = 1) (hg0 : ∀ ξ, r ≤ ‖ξ‖ → g ξ = 0)
    -- the `W` term
    {s : ℝ} (hs : 0 < s)
    (hang : ∀ i α k β ξ, i ≠ k → D.hhat i α k β ξ ≠ 0 → 2 * |Real.sin ((θ i - θ k) / 2)| ≤ s)
    {Ewin : Set ℝ} {E : ℝ} (hE : E ∈ Ewin) {α W W₀ : ℝ} (hα : 0 < α)
    (hεh : ε ≤ (D.trunc r g hg).toRModel.normInter b)
    (hW0 : 0 ≤ W) (hWω : W ≤ ‖(2 * B₁ + B₂) / 3 - (B₁ + 2 * B₂) / 3‖ / 2)
    (hH1 : ∀ (l : ι) (p : ℂ),
      W₀ ≤ Metric.infDist p (WTruncation.layerSet θ (WTruncation.hexK B₁ B₂) l) →
        ∀ z ∈ spectrum ℂ (Matrix.of fun α β : A ↦ (D.trunc r g hg).intra l α β p),
          ∀ E' ∈ Ewin, (2 + α) * (D.trunc r g hg).toRModel.normInter b ≤ ‖(E' : ℂ) - z‖)
    -- the `L` term
    {K c₀ ε₀ L : ℝ} (hK : K = max ‖(2 * B₁ + B₂) / 3‖ ‖(B₁ + 2 * B₂) / 3‖)
    (hc₀ : c₀ = 1 / (2 * (r + W + K) * ((D.trunc r g hg).toRModel.CH + 1)))
    (hε₀ : ε ≤ ε₀) (hε₀1 : ε₀ < 1)
    (hγL : 1 ≤ c₀ * Real.log ε₀⁻¹ * ε / Real.log ε⁻¹ * L)
    -- the `P` term
    {sc : ℝ} (hsc : 0 < sc) {P : ℕ} (hP1 : 1 ≤ P * sc * ε) (hP2 : (P : ℝ) ^ 2 * sc ^ 3 * ε ^ 3 ≤ 1)
    (hEs : |sc * E| ≤ 1 / 2)
    (hspec : ∀ Kt, (Kt = (2 * B₁ + B₂) / 3 ∨ Kt = (B₁ + 2 * B₂) / 3) → ∀ q,
      ∀ x ∈ spectrum ℝ ((D.trunc r g hg).toRModel.HWL b θ Kt W L q), |sc * x| ≤ 1) :
    Tendsto (fun r ↦ D.realAvg bs (cfc (fun x : ℝ ↦ gauss ε (E - x)) (D.Hreal R bs)) r) atTop
        (𝓝 (D.calT fun j α q ↦ D.diagGauss b j α ε E q)) ∧
      Tendsto (fun r ↦ D.recAvg b (cfc (fun x : ℝ ↦ gauss ε (E - x)) (D.toRModel.Hhat b 0)) r)
        atTop (𝓝 (D.calT fun j α q ↦ D.diagGauss b j α ε E q)) ∧
      (D.calT fun j α q ↦ D.diagGauss b j α ε E q).im = 0 ∧
      ‖D.calT (fun j α q ↦ D.diagGauss b j α ε E q)
          - D.calTNW θ B₁ B₂ W N (fun j α Kt q ↦
              inner ℂ (b (D.toRModel.zeroLab j α))
                ((∑ n ∈ range P, chebCoeff ε sc E n •
                    Polynomial.aeval (sc • (D.trunc r g hg).toRModel.HWL b θ Kt W L q)
                      (Polynomial.Chebyshev.T ℝ n))
                  (b (D.toRModel.zeroLab j α))))‖
        ≤ 8 * Real.exp (1 / 2) / (√(2 * Real.pi) * (1 - Real.exp (-(2 * Real.pi * ρg))))
              * (ε⁻¹ * Real.exp (-(2 * Real.pi * ρg * N)))
          + D.Cτ * ((1 + r) * Real.exp (-((r - δg) * min D.γ₁ D.γ₂))) / (Real.pi * ε ^ 2)
          + 5 * (1 / ε * Real.exp (-(α ^ 2 * (D.trunc r g hg).toRModel.normInter b ^ 2)
                / (8 * ε ^ 2))
              + (D.trunc r g hg).toRModel.normInter b ^ 2 / ε ^ 3
                * Real.exp (-2 * Real.log ((2 + α) / 2)
                  * ⌈((WTruncation.ringCount W₀ W (s * r) : ℕ) : ℝ) / 2⌉₊))
          + 12 * ((D.trunc r g hg).toRModel.CH + 1) * c₀ ^ 2
              * (1 / ε ^ 3 * (c₀ * Real.log ε₀⁻¹ * ε / Real.log ε⁻¹)⁻¹ * L
                * Real.exp (-(c₀ * Real.log ε₀⁻¹ * ε / Real.log ε⁻¹ * L)))
          + 20 / (Real.pi * P * sc * ε ^ 2) * Real.exp (-(P ^ 2 * sc ^ 2 * ε ^ 2 / 2)) := by
  obtain ⟨hc1, hc2, hc3⟩ := D.dos_eq_calT R bs b hinc hR (D.rotated_of_twisted hθ) hε E
  refine ⟨hc1, hc2, hc3, ?_⟩
  classical
  have hN0 : N ≠ 0 := hN.ne'
  have hr0 : 0 < r := hδ.trans_lt hδr
  -- Lemma 2.2
  have hTN := D.errorN_calT_gauss X hcont b hε E hρg0 h1 h1' h2 h2' N hN
  rw [D.calTN_eq_grid] at hTN
  -- Lemma 2.3
  have hTτ := D.errorTau hδ hδr.le g hg hg1 b (gridIdx ι A N) (D.gridWt N)
    (fun i _ ↦ D.gridWt_nonneg N i) (D.sum_gridWt_le hN0) (D.gridPt N)
    (fun i ↦ D.toRModel.zeroLab i.1 i.2.1) hε E
  -- Lemma 2.4
  have hTW := D.errorW_grid hθ hb h12 r g hg hg0 hang b hN0 hE hα hε hεh hs hr0 hWω hH1
  rw [WTruncation.entryBound_eq_exp hα] at hTW
  -- Lemma 2.5
  have hK0 : 0 ≤ K := by rw [hK]; exact (norm_nonneg _).trans (le_max_left _ _)
  subst hc₀
  have hTL : ‖D.calTNW θ B₁ B₂ W N (fun j α Kt q ↦
            inner ℂ (b ((D.trunc r g hg).toRModel.zeroLab j α))
              (cfc (fun x : ℝ ↦ gauss ε (E - x))
                ((D.trunc r g hg).toRModel.HW b θ Kt W q)
                (b ((D.trunc r g hg).toRModel.zeroLab j α))))
        - D.calTNW θ B₁ B₂ W N (fun j α Kt q ↦
            inner ℂ (b ((D.trunc r g hg).toRModel.zeroLab j α))
              (cfc (fun x : ℝ ↦ gauss ε (E - x))
                ((D.trunc r g hg).toRModel.HWL b θ Kt W L q)
                (b ((D.trunc r g hg).toRModel.zeroLab j α))))‖
      ≤ 12 * ((D.trunc r g hg).toRModel.CH + 1)
            * (1 / (2 * (r + W + K) * ((D.trunc r g hg).toRModel.CH + 1))) ^ 2
          * (1 / ε ^ 3 * (1 / (2 * (r + W + K) * ((D.trunc r g hg).toRModel.CH + 1))
              * Real.log ε₀⁻¹ * ε / Real.log ε⁻¹)⁻¹ * L
            * Real.exp (-(1 / (2 * (r + W + K) * ((D.trunc r g hg).toRModel.CH + 1))
              * Real.log ε₀⁻¹ * ε / Real.log ε⁻¹ * L))) := by
    unfold TBData.calTNW
    exact (D.trunc r g hg).toRModel.errorL_manuscript b θ hr0.le (by linarith) hK0
      (D.trunc_inter_supp r g hg hg0) _ (D.gridWt N) (fun i _ ↦ D.gridWt_nonneg N i)
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ ↦ D.gridWt_nonneg N i)).trans (D.sum_gridWt_le hN0))
      (D.gridPt N) (fun i ↦ Ksel B₁ B₂ (θ i.1) (D.gridPt N i))
      (fun i _ ↦ by
        rw [hK]
        rcases Ksel_mem B₁ B₂ (θ i.1) (D.gridPt N i) with e | e <;> rw [e]
        · exact le_max_left _ _
        · exact le_max_right _ _)
      (fun i ↦ i.1) (fun i ↦ i.2.1) hε hε₀ hε₀1 hγL E
  -- Lemma 2.6
  have hTP : ‖D.calTNW θ B₁ B₂ W N (fun j α Kt q ↦
            inner ℂ (b ((D.trunc r g hg).toRModel.zeroLab j α))
              (cfc (fun x : ℝ ↦ gauss ε (E - x))
                ((D.trunc r g hg).toRModel.HWL b θ Kt W L q)
                (b ((D.trunc r g hg).toRModel.zeroLab j α))))
        - D.calTNW θ B₁ B₂ W N (fun j α Kt q ↦
              inner ℂ (b (D.toRModel.zeroLab j α))
                ((∑ n ∈ range P, chebCoeff ε sc E n •
                    Polynomial.aeval (sc • (D.trunc r g hg).toRModel.HWL b θ Kt W L q)
                      (Polynomial.Chebyshev.T ℝ n))
                  (b (D.toRModel.zeroLab j α))))‖
      ≤ 20 / (Real.pi * P * sc * ε ^ 2) * Real.exp (-(P ^ 2 * sc ^ 2 * ε ^ 2 / 2)) := by
    unfold TBData.calTNW
    refine WTruncation.weighted_sum_le _ _ (fun i _ ↦ D.gridWt_nonneg N i)
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ ↦ D.gridWt_nonneg N i)).trans (D.sum_gridWt_le hN0)) _ _ (by positivity)
      fun i _ ↦ ?_
    obtain ⟨hP3, hP4⟩ := errorP ((D.trunc r g hg).toRModel.isSelfAdjoint_HWL b θ _ W L _) hε hsc
      hEs (hspec _ (Ksel_mem B₁ B₂ (θ i.1) (D.gridPt N i)) _) hP1 hP2
      (b (D.toRModel.zeroLab i.1 i.2.1)) (b.orthonormal.1 _).le
    exact hP3.trans hP4
  exact norm_sub_le_five hTN hTτ hTW hTL hTP

end Cumulative

end DosProofs
