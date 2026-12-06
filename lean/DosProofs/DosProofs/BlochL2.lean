import DosProofs.RealTrace
import DosProofs.CellIntegral
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval

/-!
# Proposition 2.1 on `ℓ²(Ω)`: the Bloch transform is unitary, and `H̃` is unique

The momentum space of the orbital `jα` is represented on the unit torus `𝕋² = (ℝ/ℤ)²`: a
quasi-periodic function `ψ̃_{jα}` on `ℝ²` corresponds to the periodic function
`t ↦ e^{i q·τ_{jα}} ψ̃_{jα}(q)`, `q = t₁ b₁ + t₂ b₂`. The momentum space is
`K = ℓ²(ι × A; L²(𝕋²))` (a finite orthogonal sum), and the Bloch transform is the linear isometric
equivalence `blochL2 : H ≃ K` that maps the basis vector of the site `(j, n, α)` to the monomial
`e^{-2πi n·t}` in the component `jα`.

* `blochL2_summable`: for absolutely summable coefficients `c`, the component `jα` of the
  Bloch transform is the continuous function `∑_n c_{(j,n,α)} e^{-2πi n·t}`, whose value at `t`
  is `e^{iq·τ_{jα}} [𝒢 c]_{jα}(q)` (`fser_coe`).
* `integral_cell_bloch`, `sum_integral_cell_bloch`: in the normalisation of Definition 2.8,
  `∑_{jα} ∫_{Γ_j^*} |[𝒢_j ψ]_α(q)|² dq = ‖ψ‖²` for absolutely summable `ψ` (a dense set), so `𝒢`
  extends to an isometry of `ℓ²(Ω)`; `blochL2` is this extension, written on the torus.
* `TBData.momentum_unique`: there is exactly one bounded operator `H̃` on `K` with `𝒢 H = H̃ 𝒢`;
  it is self-adjoint with `‖H̃‖ ≤ C_R` (`TBData.isSelfAdjoint_Hmom`, `TBData.norm_Hmom_le`).
* `TBData.momentum_formula`: on the Bloch transforms of absolutely summable vectors (a dense
  subspace) `H̃` acts by the formula (2.25) of the manuscript.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace DosProofs

open Complex ComplexConjugate MeasureTheory Filter Topology UnitAddTorus

/-- The normalised measure on `ℝ/ℤ`, as in `Mathlib.Analysis.Fourier.AddCircleMulti`. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- `L²(𝕋²)`. -/
abbrev L2T := Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))

/-- The momentum space `K = ℓ²(ι × A; L²(𝕋²))`. -/
abbrev KSp (ι A : Type*) := lp (fun _ : ι × A ↦ L2T) 2

section basis

variable {ι A : Type*} [DecidableEq ι] [DecidableEq A]

/-- The vectors `e_{jα} ⊗ e^{2πi n·t}` of `K`. -/
noncomputable def kvec (p : (ι × A) × (Fin 2 → ℤ)) : KSp ι A :=
  lp.single 2 p.1 (mFourierBasis (d := Fin 2) p.2)

theorem orthonormal_kvec : Orthonormal ℂ (kvec (ι := ι) (A := A)) := by
  rw [orthonormal_iff_ite]
  rintro ⟨i, n⟩ ⟨i', n'⟩
  simp only [kvec]
  rw [lp.inner_single_left, lp.single_apply]
  have ho := orthonormal_iff_ite.mp (mFourierBasis (d := Fin 2)).orthonormal n n'
  by_cases h : i = i'
  · subst h
    simp only [Pi.single_eq_same, ho, Prod.mk.injEq, true_and]
  · rw [Pi.single_eq_of_ne h, inner_zero_right]
    simp [h]

theorem orthogonal_kvec_eq_bot :
    (Submodule.span ℂ (Set.range (kvec (ι := ι) (A := A))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  have h0 : ∀ i n, inner ℂ (mFourierBasis (d := Fin 2) n) (f i) = 0 := fun i n ↦ by
    have := hf (kvec (i, n)) (Submodule.subset_span ⟨(i, n), rfl⟩)
    rwa [kvec, lp.inner_single_left] at this
  have hi : ∀ i, f i = 0 := fun i ↦ by
    have : (mFourierBasis (d := Fin 2)).repr (f i) = 0 := by
      ext n
      rw [HilbertBasis.repr_apply_apply, h0]
      rfl
    simpa using this
  apply lp.ext
  funext i
  rw [hi i]
  rfl

/-- The Hilbert basis `e_{jα} ⊗ e^{2πi n·t}` of `K`. -/
def kbasis : HilbertBasis ((ι × A) × (Fin 2 → ℤ)) ℂ (KSp ι A) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_kvec orthogonal_kvec_eq_bot

theorem coe_kbasis : ⇑(kbasis (ι := ι) (A := A)) = kvec :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

end basis

/-- The coordinates: the site `(j, n, α)` goes to the orbital `jα` and the frequency `-n`. -/
def siteEquiv (ι A : Type*) : Site ι A ≃ (ι × A) × (Fin 2 → ℤ) where
  toFun x := ((x.1, x.2.2), ![-x.2.1.1, -x.2.1.2])
  invFun p := (p.1.1, (-p.2 0, -p.2 1), p.1.2)
  left_inv x := by simp
  right_inv p := by
    ext i
    · rfl
    · rfl
    · fin_cases i <;> simp

section bloch

variable {ι A : Type*} [DecidableEq ι] [DecidableEq A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The basis `b` indexed by the coordinates `(jα, -n)`. -/
def reindexBasis (b : HilbertBasis (Site ι A) ℂ H) :
    HilbertBasis ((ι × A) × (Fin 2 → ℤ)) ℂ H :=
  HilbertBasis.mk (v := b ∘ (siteEquiv ι A).symm)
    (b.orthonormal.comp _ (siteEquiv ι A).symm.injective)
    (by rw [EquivLike.range_comp, b.dense_span])

theorem reindexBasis_apply (b : HilbertBasis (Site ι A) ℂ H) (p : (ι × A) × (Fin 2 → ℤ)) :
    reindexBasis b p = b ((siteEquiv ι A).symm p) := by
  unfold reindexBasis; rw [HilbertBasis.coe_mk]; rfl

/-- **The Bloch transform** `𝒢 : ℓ²(Ω) → K`, a linear isometric equivalence (unitary). -/
def blochL2 (b : HilbertBasis (Site ι A) ℂ H) : H ≃ₗᵢ[ℂ] KSp ι A :=
  (reindexBasis b).repr.trans (kbasis (ι := ι) (A := A)).repr.symm

theorem blochL2_basis (b : HilbertBasis (Site ι A) ℂ H) (x : Site ι A) :
    blochL2 b (b x) = kvec (siteEquiv ι A x) := by
  have h1 : b x = reindexBasis b (siteEquiv ι A x) := by
    rw [reindexBasis_apply, Equiv.symm_apply_apply]
  unfold blochL2
  rw [LinearIsometryEquiv.trans_apply, h1, HilbertBasis.repr_self, HilbertBasis.repr_symm_single,
    coe_kbasis]

theorem inner_blochL2 (b : HilbertBasis (Site ι A) ℂ H) (ψ : H) (i : ι × A) (m : Fin 2 → ℤ) :
    inner ℂ (mFourierBasis (d := Fin 2) m) ((blochL2 b ψ) i)
      = b.repr ψ ((siteEquiv ι A).symm (i, m)) := by
  have h1 : inner ℂ (mFourierBasis (d := Fin 2) m) ((blochL2 b ψ) i)
      = inner ℂ (kvec (i, m)) (blochL2 b ψ) := by
    rw [kvec, lp.inner_single_left]
  have h2 : kvec (i, m) = blochL2 b (b ((siteEquiv ι A).symm (i, m))) := by
    rw [blochL2_basis, Equiv.apply_symm_apply]
  rw [h1, h2, LinearIsometryEquiv.inner_map_map, b.repr_apply_apply]

end bloch

/-! ### Absolutely summable vectors: the components are continuous Fourier series -/

/-- `n ↦ -n`, from `ℤ × ℤ` to `ℤ^{Fin 2}`. -/
def negPair : ℤ × ℤ ≃ (Fin 2 → ℤ) where
  toFun n := ![-n.1, -n.2]
  invFun m := (-m 0, -m 1)
  left_inv n := by simp
  right_inv m := by
    ext k
    fin_cases k <;> simp

theorem siteEquiv_symm_negPair {ι A : Type*} (j : ι) (α : A) (n : ℤ × ℤ) :
    (siteEquiv ι A).symm ((j, α), negPair n) = (j, n, α) := by
  simp [siteEquiv, negPair]

theorem mFourier_negPair (n : ℤ × ℤ) (s : Fin 2 → ℝ) :
    mFourier (negPair n) (fun k ↦ ((s k : ℝ) : UnitAddCircle))
      = exp (-(2 * (Real.pi : ℂ) * I * ((n.1 : ℂ) * s 0 + (n.2 : ℂ) * s 1))) := by
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, negPair, Equiv.coe_fn_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, fourier_coe_apply]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

section series

variable {ι A : Type*}

/-- The Fourier series `∑_m c_{(j,-m,α)} e^{2πi m·t}` of the component `jα`, a continuous function
on the torus. -/
def fser (c : Site ι A → ℂ) (i : ι × A) : C(UnitAddTorus (Fin 2), ℂ) :=
  ∑' m : Fin 2 → ℤ, c ((siteEquiv ι A).symm (i, m)) • mFourier m

theorem summable_fser {c : Site ι A → ℂ} (hc : Summable fun x ↦ ‖c x‖) (i : ι × A) :
    Summable fun m : Fin 2 → ℤ ↦ c ((siteEquiv ι A).symm (i, m)) • mFourier m := by
  refine Summable.of_norm ?_
  have hi : Function.Injective fun m : Fin 2 → ℤ ↦ (siteEquiv ι A).symm (i, m) :=
    fun m m' h ↦ by simpa using (siteEquiv ι A).symm.injective h
  refine (hc.comp_injective hi).congr fun m ↦ ?_
  rw [norm_smul, mFourier_norm, mul_one]
  rfl

/-- The value of the series at the point `t = (s₀, s₁)` of the torus is
`e^{iq·τ_{jα}} [𝒢 c]_{jα}(q)` with `q = s₀ b₁ + s₁ b₂`. -/
theorem fser_coe (D : TBData ι A) {c : Site ι A → ℂ} (hc : Summable fun x ↦ ‖c x‖) (j : ι)
    (α : A) (s : Fin 2 → ℝ) :
    fser c (j, α) (fun k ↦ ((s k : ℝ) : UnitAddCircle))
      = exp (I * (dot ((s 0 : ℂ) * D.b₁ j + (s 1 : ℂ) * D.b₂ j) (D.τ j α) : ℝ))
        * D.bloch c j α ((s 0 : ℂ) * D.b₁ j + (s 1 : ℂ) * D.b₂ j) := by
  set q := (s 0 : ℂ) * D.b₁ j + (s 1 : ℂ) * D.b₂ j with hq
  have hm : ∀ (x : ℝ) (v z : ℂ), dot ((x : ℂ) * v) z = x * dot v z := fun x v z ↦ by
    simp only [dot, mul_re, mul_im, ofReal_re, ofReal_im]; ring
  have hd : ∀ n : ℤ × ℤ, dot q (D.pos (j, n, α))
      = 2 * Real.pi * (n.1 * s 0 + n.2 * s 1) + dot q (D.τ j α) := by
    intro n
    simp only [TBData.pos, dot_add_right, dot_pt, hq, dot_add_left, hm, D.dual₁₁, D.dual₁₂,
      D.dual₂₁, D.dual₂₂]
    ring
  have hev := ((summable_fser hc (j, α)).hasSum.map
    (ContinuousMap.evalCLM (R := ℂ) (M := ℂ) (fun k ↦ ((s k : ℝ) : UnitAddCircle)))
    (ContinuousMap.evalCLM (R := ℂ) (M := ℂ) _).continuous).tsum_eq
  simp only [Function.comp_def, ContinuousMap.evalCLM_apply] at hev
  unfold fser
  rw [← hev, ← negPair.tsum_eq, TBData.bloch, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [ContinuousMap.smul_apply, smul_eq_mul, siteEquiv_symm_negPair, mFourier_negPair, hd,
    mul_comm (c _), ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

end series

section l2

variable {ι A : Type*} [DecidableEq ι] [DecidableEq A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The Bloch transform of an absolutely summable vector**: the component `jα` of `𝒢ψ` is the
continuous Fourier series `fser c (j, α)` of the coefficients `c_x = ⟨b_x, ψ⟩`. -/
theorem blochL2_summable (b : HilbertBasis (Site ι A) ℂ H) (ψ : H)
    (hc : Summable fun x ↦ ‖b.repr ψ x‖) (i : ι × A) :
    (blochL2 b ψ) i = ContinuousMap.toLp (E := ℂ) 2 volume ℂ (fser (fun x ↦ b.repr ψ x) i) := by
  have h1 := (mFourierBasis (d := Fin 2)).hasSum_repr ((blochL2 b ψ) i)
  have h2 := (summable_fser hc i).hasSum.map (ContinuousMap.toLp (E := ℂ) 2 volume ℂ)
    (ContinuousMap.toLp (E := ℂ) 2 volume ℂ).continuous
  refine h1.unique ?_
  convert h2 using 1
  · funext m
    rw [Function.comp_apply, map_smul, HilbertBasis.repr_apply_apply, inner_blochL2,
      coe_mFourierBasis]
  · rfl

end l2

/-! ### The manuscript normalisation: `𝒢_j` is an isometry into `L²(Γ_j^*)` -/

section parseval

variable {ι A : Type*} [DecidableEq ι] [DecidableEq A] [Fintype ι] [Fintype A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Parseval in the component `jα`: `‖(𝒢ψ)_{jα}‖² = ∑_m |c_{(j,-m,α)}|²`. -/
theorem norm_sq_blochL2_apply (b : HilbertBasis (Site ι A) ℂ H) (ψ : H) (i : ι × A) :
    ‖(blochL2 b ψ) i‖ ^ 2 = ∑' m, ‖b.repr ψ ((siteEquiv ι A).symm (i, m))‖ ^ 2 := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum h2 ((mFourierBasis (d := Fin 2)).repr ((blochL2 b ψ) i))
  rw [LinearIsometryEquiv.norm_map] at h
  have e2 : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  simp only [e2, Real.rpow_natCast] at h
  rw [h]
  refine tsum_congr fun m ↦ ?_
  rw [HilbertBasis.repr_apply_apply, inner_blochL2]

/-- The `L²` norm of a continuous function on the torus. -/
theorem norm_sq_toLp (F : C(UnitAddTorus (Fin 2), ℂ)) :
    ((‖ContinuousMap.toLp (E := ℂ) 2 volume ℂ F‖ ^ 2 : ℝ) : ℂ)
      = ∫ t, ((‖F t‖ ^ 2 : ℝ) : ℂ) := by
  have h : inner ℂ (ContinuousMap.toLp (E := ℂ) 2 volume ℂ F) (ContinuousMap.toLp (E := ℂ) 2 volume ℂ F)
      = ((‖ContinuousMap.toLp (E := ℂ) 2 volume ℂ F‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [← h, ContinuousMap.inner_toLp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only
  rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]

/-- An integral over the torus as an integral over `[0,1)²`. -/
theorem integral_torus_Ico (Φ : UnitAddTorus (Fin 2) → ℂ) :
    ∫ t, Φ t = ∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1,
      Φ (fun k ↦ (((![p.1, p.2] : Fin 2 → ℝ) k : ℝ) : UnitAddCircle)) := by
  rw [integral_preimage Φ 0]
  have hset : {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin 2 → ℝ) i) ((0 : Fin 2 → ℝ) i + 1)}
      = Set.pi Set.univ fun _ ↦ Set.Ioc (0 : ℝ) 1 := by
    ext x; simp
  have hpi : (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioc (0 : ℝ) 1)
      =ᵐ[volume] Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1 := by
    rw [MeasureTheory.volume_pi]
    exact Measure.ae_eq_set_pi fun i _ ↦ Ico_ae_eq_Ioc.symm
  rw [hset, setIntegral_congr_set hpi]
  have hpre : (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ⁻¹'
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) = Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) 1 := by
    ext x
    simp [Fin.forall_fin_two]
  have h := (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding
    (fun p : ℝ × ℝ ↦ Φ (fun k ↦ (((![p.1, p.2] : Fin 2 → ℝ) k : ℝ) : UnitAddCircle)))
    (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)
  rw [hpre] at h
  rw [← h]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico) fun x _ ↦ ?_
  congr 1
  funext k
  fin_cases k <;> rfl

/-- **The Bloch transform in the normalisation of Definition 2.8 is an isometry.** For a vector
`ψ` with absolutely summable coefficients `c_x = ⟨b_x, ψ⟩` (a dense set),
`∫_{Γ_j^*} |[𝒢_j ψ]_α(q)|² dq = ∑_R |ψ_{(R,jα)}|²`, where
`[𝒢_j ψ]_α(q) = (c_j^*)⁻¹ ∑_R e^{-iq·(R+τ_{jα})} ψ_{(R,jα)}` and `Γ_j^* = B_j [0,1)²`. -/
theorem integral_cell_bloch (D : TBData ι A) (b : HilbertBasis (Site ι A) ℂ H) (ψ : H)
    (hc : Summable fun x ↦ ‖b.repr ψ x‖) (j : ι) (α : A) :
    ∫ q in cell (D.b₁ j) (D.b₂ j), ‖(D.cst j : ℂ)⁻¹ * D.bloch (fun x ↦ b.repr ψ x) j α q‖ ^ 2
      = ∑' n : ℤ × ℤ, ‖b.repr ψ (j, n, α)‖ ^ 2 := by
  set c : Site ι A → ℂ := fun x ↦ b.repr ψ x with hcdef
  set F := fser c (j, α)
  -- the integrand on `[0,1)²`
  have hval : ∀ p : ℝ × ℝ, ‖D.bloch c j α ((p.1 : ℂ) * D.b₁ j + (p.2 : ℂ) * D.b₂ j)‖
      = ‖F (fun k ↦ (((![p.1, p.2] : Fin 2 → ℝ) k : ℝ) : UnitAddCircle))‖ := fun p ↦ by
    have h := fser_coe D hc j α ![p.1, p.2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [h, norm_mul, norm_exp_I_mul, one_mul]
  have hS : MeasurableSet (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) :=
    measurableSet_Ico.prod measurableSet_Ico
  have hcv := integral_image_cellMap (D.hB j) hS
    (fun q ↦ ((‖D.bloch c j α q‖ ^ 2 : ℝ) : ℂ))
  have htor := integral_torus_Ico (fun t ↦ ((‖F t‖ ^ 2 : ℝ) : ℂ))
  have hL2 := norm_sq_toLp F
  rw [← blochL2_summable b ψ hc (j, α), norm_sq_blochL2_apply] at hL2
  -- the sum over `m` is the sum over `n = -m`
  have hsum : ∑' m, ‖b.repr ψ ((siteEquiv ι A).symm ((j, α), m))‖ ^ 2
      = ∑' n : ℤ × ℤ, ‖b.repr ψ (j, n, α)‖ ^ 2 := by
    rw [← negPair.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    rw [siteEquiv_symm_negPair]
  rw [hsum] at hL2
  have hmain : ∫ q in cell (D.b₁ j) (D.b₂ j), ((‖D.bloch c j α q‖ ^ 2 : ℝ) : ℂ)
      = (D.recipVol j : ℂ) * ((∑' n : ℤ × ℤ, ‖b.repr ψ (j, n, α)‖ ^ 2 : ℝ) : ℂ) := by
    rw [cell, hcv, hL2, htor, ← TBData.recipVol, Complex.real_smul]
    congr 1
    refine setIntegral_congr_fun hS fun p _ ↦ ?_
    rw [hval p]
  have hcst : ((D.cst j : ℝ) ^ 2) = D.recipVol j := by
    have := D.cst_sq j
    rw [← Complex.ofReal_mul] at this
    exact_mod_cast (sq (D.cst j)).trans (Complex.ofReal_injective this)
  have hpos := D.cst_pos j
  have hint : ∀ q, ‖(D.cst j : ℂ)⁻¹ * D.bloch c j α q‖ ^ 2
      = (D.recipVol j)⁻¹ * ‖D.bloch c j α q‖ ^ 2 := fun q ↦ by
    rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, inv_pow,
      hcst]
  simp_rw [hint]
  rw [integral_const_mul]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← integral_complex_ofReal, hmain, ← mul_assoc, Complex.ofReal_inv,
    inv_mul_cancel₀, one_mul]
  rw [← hcst]
  exact_mod_cast (pow_pos hpos 2).ne'

/-- Parseval for the site basis: `‖ψ‖² = ∑_x |c_x|²`. -/
theorem norm_sq_eq_tsum_repr (b : HilbertBasis (Site ι A) ℂ H) (ψ : H) :
    ‖ψ‖ ^ 2 = ∑' x, ‖b.repr ψ x‖ ^ 2 := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum h2 (b.repr ψ)
  rw [LinearIsometryEquiv.norm_map] at h
  have e2 : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  simpa only [e2, Real.rpow_natCast] using h

/-- **`𝒢 = ⊕_j 𝒢_j` is an isometry from `ℓ²(Ω)` into `⊕_j L²(Γ_j^*; ℂ^{|𝒜_j|})`**, on the dense set of
vectors with absolutely summable coefficients. -/
theorem sum_integral_cell_bloch (D : TBData ι A) (b : HilbertBasis (Site ι A) ℂ H) (ψ : H)
    (hc : Summable fun x ↦ ‖b.repr ψ x‖) :
    ∑ j, ∑ α, ∫ q in cell (D.b₁ j) (D.b₂ j),
        ‖(D.cst j : ℂ)⁻¹ * D.bloch (fun x ↦ b.repr ψ x) j α q‖ ^ 2 = ‖ψ‖ ^ 2 := by
  simp_rw [integral_cell_bloch D b ψ hc]
  rw [norm_sq_eq_tsum_repr b ψ]
  have hs : Summable fun x ↦ ‖((‖b.repr ψ x‖ ^ 2 : ℝ) : ℂ)‖ := by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have hm := (lp.memℓp (b.repr ψ)).summable h2
    have e2 : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
    simp only [e2, Real.rpow_natCast] at hm
    refine hm.congr fun x ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h := TBData.tsum_site hs
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum, h]
  push_cast
  rfl

end parseval

/-! ### The momentum space Hamiltonian -/

namespace TBData

section momentum

variable {ι A : Type*} [DecidableEq ι] [DecidableEq A] [Fintype ι] [Fintype A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The momentum space Hamiltonian `H̃ = 𝒢 H 𝒢⁻¹` on `K`. -/
def Hmom (D : TBData ι A) (R : D.RealData) (b : HilbertBasis (Site ι A) ℂ H) :
    KSp ι A →L[ℂ] KSp ι A :=
  ((blochL2 b).toContinuousLinearEquiv : H →L[ℂ] KSp ι A) ∘L D.Hreal R b
    ∘L ((blochL2 b).symm.toContinuousLinearEquiv : KSp ι A →L[ℂ] H)

theorem Hmom_bloch (D : TBData ι A) (R : D.RealData) (b : HilbertBasis (Site ι A) ℂ H) (ψ : H) :
    D.Hmom R b (blochL2 b ψ) = blochL2 b (D.Hreal R b ψ) := by
  simp [Hmom]

/-- **Proposition 2.1, uniqueness.** There is exactly one bounded operator `H̃` on the momentum
space `K` with `𝒢 H = H̃ 𝒢`. -/
theorem momentum_unique (D : TBData ι A) (R : D.RealData) (b : HilbertBasis (Site ι A) ℂ H) :
    ∃! T : KSp ι A →L[ℂ] KSp ι A, ∀ ψ, blochL2 b (D.Hreal R b ψ) = T (blochL2 b ψ) := by
  refine ⟨D.Hmom R b, fun ψ ↦ (D.Hmom_bloch R b ψ).symm, fun T hT ↦ ?_⟩
  ext1 φ
  have h := hT ((blochL2 b).symm φ)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  rw [← h, ← Hmom_bloch, LinearIsometryEquiv.apply_symm_apply]

/-- `H̃` is self-adjoint, with `‖H̃‖ ≤ C_R`. -/
theorem isSelfAdjoint_Hmom (D : TBData ι A) (R : D.RealData) (b : HilbertBasis (Site ι A) ℂ H) :
    IsSelfAdjoint (D.Hmom R b) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro φ φ'
  obtain ⟨ψ, rfl⟩ := (blochL2 b).surjective φ
  obtain ⟨ψ', rfl⟩ := (blochL2 b).surjective φ'
  simp only [ContinuousLinearMap.coe_coe, Hmom_bloch, LinearIsometryEquiv.inner_map_map]
  exact (D.isSelfAdjoint_Hreal R b).isSymmetric ψ ψ'

theorem norm_Hmom_le (D : TBData ι A) (R : D.RealData) (b : HilbertBasis (Site ι A) ℂ H) :
    ‖D.Hmom R b‖ ≤ D.CR R := by
  refine ContinuousLinearMap.opNorm_le_bound _ (D.CR_nonneg R) fun φ ↦ ?_
  obtain ⟨ψ, rfl⟩ := (blochL2 b).surjective φ
  rw [Hmom_bloch, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  exact (D.Hreal R b).le_of_opNorm_le (D.norm_Hreal_le R b) ψ

/-- The coefficients of `Hψ` are `∑_y H_{xy} c_y`. -/
theorem repr_Hreal (D : TBData ι A) (R : D.RealData) (b : HilbertBasis (Site ι A) ℂ H) (ψ : H)
    (x : Site ι A) : b.repr (D.Hreal R b ψ) x = D.Hmat R (fun y ↦ b.repr ψ y) x := by
  rw [b.repr_apply_apply, TBData.Hmat]
  refine (inner_apply_eq_tsum b (D.Hreal R b) x ψ).tsum_eq.symm.trans (tsum_congr fun y ↦ ?_)
  rw [D.Hreal_entry, b.repr_apply_apply]

-- `summable_Hmat` (in `RealTrace`): `H` maps absolutely summable coefficients to absolutely
-- summable coefficients.

/-- **Proposition 2.1 on `ℓ²(Ω)`.** Let `ψ` have absolutely summable coefficients
`c_x = ⟨b_x, ψ⟩` (a dense set of vectors). The component `jα` of `H̃ 𝒢 ψ` is the continuous function
whose value at `t = (s₀, s₁)` is `e^{iq·τ_{jα}}` times the right side of (2.25) at
`q = s₀ b₁ + s₁ b₂`, where `[𝒢_k c]_β` is the value of the component `kβ` of `𝒢ψ`
(`blochL2_summable`, `fser_coe`). -/
theorem momentum_formula (D : TBData ι A) (R : D.RealData) (b : HilbertBasis (Site ι A) ℂ H)
    (ψ : H) (hc : Summable fun x ↦ ‖b.repr ψ x‖) (j : ι) (α : A) :
    (D.Hmom R b (blochL2 b ψ)) (j, α)
        = ContinuousMap.toLp (E := ℂ) 2 volume ℂ
            (fser (D.Hmat R fun x ↦ b.repr ψ x) (j, α))
      ∧ ∀ s : Fin 2 → ℝ,
        fser (D.Hmat R fun x ↦ b.repr ψ x) (j, α) (fun k ↦ ((s k : ℝ) : UnitAddCircle))
          = exp (I * (dot ((s 0 : ℂ) * D.b₁ j + (s 1 : ℂ) * D.b₂ j) (D.τ j α) : ℝ))
            * ∑ k, if k = j then ∑ β, D.intra j α β ((s 0 : ℂ) * D.b₁ j + (s 1 : ℂ) * D.b₂ j)
                * D.bloch (fun x ↦ b.repr ψ x) j β ((s 0 : ℂ) * D.b₁ j + (s 1 : ℂ) * D.b₂ j)
              else ∑ β, ∑' m, D.cterm j α k β ((s 0 : ℂ) * D.b₁ j + (s 1 : ℂ) * D.b₂ j) m
                * D.bloch (fun x ↦ b.repr ψ x) k β
                  ((s 0 : ℂ) * D.b₁ j + (s 1 : ℂ) * D.b₂ j + pt (D.b₁ j) (D.b₂ j) m) := by
  have hrep : (fun x ↦ b.repr (D.Hreal R b ψ) x) = D.Hmat R fun x ↦ b.repr ψ x :=
    funext (D.repr_Hreal R b ψ)
  have hsum : Summable fun x ↦ ‖b.repr (D.Hreal R b ψ) x‖ := by
    simpa only [D.repr_Hreal R b ψ] using D.summable_Hmat R hc
  refine ⟨?_, fun s ↦ ?_⟩
  · rw [Hmom_bloch, blochL2_summable b _ hsum, hrep]
  · rw [fser_coe D (D.summable_Hmat R hc), D.bloch_Hmat R hc]

end momentum

end TBData

end DosProofs

end
