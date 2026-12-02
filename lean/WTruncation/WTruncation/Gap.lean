import WTruncation.Concrete

/-!
# Step 4, first sentence: the gap of the intralayer part from its blocks

The intralayer part `D` is block diagonal: its entries join only labels of the same site
(for the trilayer a site is a pair `(G, i)`, and its labels are `(G, iα)`, `α ∈ 𝒜_i`). If every
block of a site at Dirac distance at least `W₀` satisfies `‖(E - D) φ‖ ≥ η ‖φ‖`, then the same
holds for every vector supported on the labels at Dirac distance at least `W₀`. This is the
operator form of (H1) that `entry_bound` uses.

* `hasSum_norm_sq_inner`: Parseval's identity for the Hilbert basis.
* `norm_sq_proj`: `‖P_U φ‖² = ∑_{x ∈ U} |⟨b x, φ⟩|²`.
* `gap_of_blocks`: the lower bound for all blocks gives the lower bound for their direct sum.
* `lower_bound_of_spectrum`: for a self-adjoint operator `T` whose spectrum has distance at
  least `η` from `E`, `‖(E - T) v‖ ≥ η ‖v‖`. For a Hermitian block this is the statement
  that its eigenvalues do not lie in `(E - η, E + η)`, which is (H1).
* `gap_of_site_blocks`: `gap_of_blocks` for the sites `(lay x, G x)` of `IsLayerOperator`.
-/

namespace WTruncation

open scoped InnerProductSpace

open Complex Metric

section Parseval

variable {Ω : Type*} {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
  {b : HilbertBasis Ω ℂ ℋ} {D : ℋ →L[ℂ] ℋ} {E η : ℝ}

omit [CompleteSpace ℋ] in
/-- Parseval's identity: `‖φ‖² = ∑_x |⟨b x, φ⟩|²`. -/
theorem hasSum_norm_sq_inner (φ : ℋ) : HasSum (fun x ↦ ‖⟪b x, φ⟫_ℂ‖ ^ 2) (‖φ‖ ^ 2) := by
  have h := Complex.hasSum_re (b.hasSum_inner_mul_inner φ φ)
  have e : (fun x ↦ (⟪φ, b x⟫_ℂ * ⟪b x, φ⟫_ℂ).re) = fun x ↦ ‖⟪b x, φ⟫_ℂ‖ ^ 2 := by
    ext x
    rw [← inner_conj_symm φ (b x), Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have e2 : (⟪φ, φ⟫_ℂ).re = ‖φ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    exact_mod_cast rfl
  rwa [e, e2] at h

/-- `‖P_U φ‖² = ∑_{x ∈ U} |⟨b x, φ⟩|²`. -/
theorem norm_sq_proj (U : Set Ω) (φ : ℋ) :
    ‖proj b U φ‖ ^ 2 = ∑' x : U, ‖⟪b x, φ⟫_ℂ‖ ^ 2 := by
  classical
  rw [tsum_subtype U (fun x ↦ ‖⟪b x, φ⟫_ℂ‖ ^ 2),
    ← (hasSum_norm_sq_inner (b := b) (proj b U φ)).tsum_eq]
  congr 1
  ext x
  rw [inner_proj]
  by_cases hx : x ∈ U
  · rw [proj_apply_mem hx, Set.indicator_of_mem hx]
  · rw [proj_apply_notMem hx, inner_zero_left, norm_zero, Set.indicator_of_notMem hx,
      zero_pow two_ne_zero]

/-- **Direct sum of blocks.** Let `D` join only labels of the same site. If, for every site `s`
of a set `O` of sites, `‖(E - D) φ‖ ≥ η ‖φ‖` for all `φ` supported on the labels of `s`, then
`‖(E - D) ψ‖ ≥ η ‖ψ‖` for all `ψ` supported on the labels of the sites of `O`. -/
theorem gap_of_blocks {S : Type*} (site : Ω → S)
    (hD : ∀ x y, ⟪b x, D (b y)⟫_ℂ ≠ 0 → site x = site y) (O : Set S) (hη : 0 ≤ η)
    (hblock : ∀ s ∈ O, ∀ φ : ℋ, proj b (site ⁻¹' {s}) φ = φ →
      η * ‖φ‖ ≤ ‖(E : ℂ) • φ - D φ‖)
    (ψ : ℋ) (hψ : proj b (site ⁻¹' O) ψ = ψ) : η * ‖ψ‖ ≤ ‖(E : ℂ) • ψ - D ψ‖ := by
  have hcomm : ∀ s, proj b (site ⁻¹' {s}) * D = D * proj b (site ⁻¹' {s}) := fun s ↦
    proj_comm fun x y hxy ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [hD x y hxy]
  have hsite : ∀ s, η * ‖proj b (site ⁻¹' {s}) ψ‖
      ≤ ‖proj b (site ⁻¹' {s}) ((E : ℂ) • ψ - D ψ)‖ := by
    intro s
    have e : proj b (site ⁻¹' {s}) ((E : ℂ) • ψ - D ψ)
        = (E : ℂ) • proj b (site ⁻¹' {s}) ψ - D (proj b (site ⁻¹' {s}) ψ) := by
      rw [map_sub, map_smul]
      congr 1
      exact congrArg (fun T : ℋ →L[ℂ] ℋ ↦ T ψ) (hcomm s)
    by_cases hs : s ∈ O
    · rw [e]
      exact hblock s hs _
        (congrArg (fun T : ℋ →L[ℂ] ℋ ↦ T ψ) (proj_idem (b := b) (site ⁻¹' {s})))
    · have h0 : proj b (site ⁻¹' {s}) ψ = 0 := by
        have hdis : Disjoint (site ⁻¹' {s}) (site ⁻¹' O) := by
          rw [Set.disjoint_left]
          intro x hx hx'
          have hxs : site x = s := hx
          exact hs (hxs ▸ hx')
        rw [← hψ]
        exact congrArg (fun T : ℋ →L[ℂ] ℋ ↦ T ψ) (proj_mul_proj_of_disjoint (b := b) hdis)
      rw [h0, norm_zero, mul_zero]
      exact norm_nonneg _
  have hA := (hasSum_norm_sq_inner (b := b) ψ).tsum_fiberwise site
  have hC := (hasSum_norm_sq_inner (b := b) ((E : ℂ) • ψ - D ψ)).tsum_fiberwise site
  have hle : η ^ 2 * ‖ψ‖ ^ 2 ≤ ‖(E : ℂ) • ψ - D ψ‖ ^ 2 := by
    refine hasSum_le (fun s ↦ ?_) (hA.mul_left (η ^ 2)) hC
    rw [← norm_sq_proj, ← norm_sq_proj, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hsite s) 2
  rw [← mul_pow] at hle
  exact le_of_sq_le_sq hle (norm_nonneg _)

end Parseval

section Spectrum

variable {𝒢 : Type*} [NormedAddCommGroup 𝒢] [InnerProductSpace ℂ 𝒢] [CompleteSpace 𝒢]

/-- For a self-adjoint operator `T` whose spectrum has distance at least `η > 0` from `E`,
`‖(E - T) v‖ ≥ η ‖v‖`. -/
theorem lower_bound_of_spectrum {T : 𝒢 →L[ℂ] 𝒢} (hT : IsSelfAdjoint T) {E η : ℝ} (hη : 0 < η)
    (hsp : ∀ t ∈ spectrum ℂ T, η ≤ ‖(E : ℂ) - t‖) (v : 𝒢) :
    η * ‖v‖ ≤ ‖(E : ℂ) • v - T v‖ := by
  have := hT.isStarNormal
  have hz : ∀ t ∈ spectrum ℂ T, (E : ℂ) ≠ t := fun t ht h ↦ by
    have h1 := hsp t ht
    rw [h, sub_self, norm_zero] at h1
    linarith
  have h1 := congrArg (fun X : 𝒢 →L[ℂ] 𝒢 ↦ X v) (res_mul_sub T hz)
  simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, algebraMap_apply'] at h1
  have h2 := norm_res_le T hη hsp
  have h3 := (res T (E : ℂ)).le_opNorm ((E : ℂ) • v - T v)
  rw [h1] at h3
  have h4 : ‖res T (E : ℂ)‖ * ‖(E : ℂ) • v - T v‖ ≤ 1 / η * ‖(E : ℂ) • v - T v‖ :=
    mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have h5 : ‖v‖ ≤ 1 / η * ‖(E : ℂ) • v - T v‖ := h3.trans h4
  calc η * ‖v‖ ≤ η * (1 / η * ‖(E : ℂ) • v - T v‖) := mul_le_mul_of_nonneg_left h5 hη.le
    _ = ‖(E : ℂ) • v - T v‖ := by
        field_simp

end Spectrum

section Sites

variable {ι Ω : Type*} [Fintype ι] {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
  [CompleteSpace ℋ] {b : HilbertBasis Ω ℂ ℋ} {D V : ℋ →L[ℂ] ℋ} {θ : ι → ℝ} {q : ℂ}
  {lay : Ω → ι} {G : Ω → ι → ℂ} {Λ : AddSubgroup ℂ} {K0 : Set ℂ} {τ W₀ s E h η : ℝ}

/-- **Step 4, first sentence.** The site of a label `x` is `(lay x, G x)`; the labels of a site
`(i, g)` are `{x | lay x = i ∧ G x = g}` and its momentum is `q + ∑ t, g t`. If every block of
a site at Dirac distance at least `W₀` satisfies `‖(E - D) φ‖ ≥ η ‖φ‖`, then so does the
restriction of `D` to all labels at Dirac distance at least `W₀`. -/
theorem gap_of_site_blocks (hH : IsLayerOperator b D V θ q lay G Λ K0 τ s h) (hη : 0 ≤ η)
    (hblock : ∀ (i : ι) (g : ι → ℂ), W₀ ≤ infDist (q + ∑ t, g t) (layerSet θ K0 i) →
      ∀ φ : ℋ, proj b {x | lay x = i ∧ G x = g} φ = φ → η * ‖φ‖ ≤ ‖(E : ℂ) • φ - D φ‖)
    (ψ : ℋ) (hψ : proj b {x | W₀ ≤ dirac θ q lay G K0 x} ψ = ψ) :
    η * ‖ψ‖ ≤ ‖(E : ℂ) • ψ - D ψ‖ := by
  refine gap_of_blocks (b := b) (fun x ↦ (lay x, G x))
    (fun x y hxy ↦ Prod.ext (hH.intra x y hxy).1 (hH.intra x y hxy).2)
    {p : ι × (ι → ℂ) | W₀ ≤ infDist (q + ∑ t, p.2 t) (layerSet θ K0 p.1)} hη ?_ ψ hψ
  rintro ⟨i, g⟩ hs φ hφ
  refine hblock i g hs φ ?_
  have hset : {x | lay x = i ∧ G x = g} = (fun x ↦ (lay x, G x)) ⁻¹' {(i, g)} := by
    ext x
    simp [Prod.ext_iff]
  rw [hset]
  exact hφ

end Sites

end WTruncation
