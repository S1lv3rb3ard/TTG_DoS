import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import DosProofs.Covariance

/-!
# Covariance of `f(Ĥ_q)` (Lemma S2.1 at the operator level, Lemma S2.6, Proposition 2.3 (i))

* `cfc_unitary_conj`: `f(u⋆ a u) = u⋆ f(a) u` for a unitary `u` and a self-adjoint `a` of a unital
  C⋆-algebra, with `f` continuous on the spectrum of `a`.
* `ext_of_entries`: a bounded operator is determined by its matrix in a Hilbert basis.
* `exists_unitary_of_perm`: for a Hilbert basis `b`, a bijection `Φ` of its index set and
  unimodular `c`, there is a unitary `V` with `V b_x = c_x b_{Φx}`.
* `conj_eq_of_entries`: if `[T]_{Φx,Φy} = c_x conj(c_y) [T']_{x,y}`, then `V⋆ T V = T'`.
* `diag_cfc_covariant`: then `[f(T')]_{x,x} = [f(T)]_{Φx,Φx}`.
* `Hopping.diag_cfc_shift`: Lemma S2.1 for the entries (2.35): if bounded self-adjoint operators
  `T q` have the matrix entries `M.entry q` in a Hilbert basis indexed by the labels, then
  `[f(T (q + ∑ g))]_{x,x} = [f(T q)]_{Φx,Φx}`, where `Φ` is the shift of the labels by `g`.
* `Hopping.diag_cfc_periodic`: Lemma S2.6, the case `Φ x = x`.
-/

namespace DosProofs

open ComplexConjugate Complex

section CStar

variable {A : Type*} [CStarAlgebra A]

/-- `f(u⋆ a u) = u⋆ f(a) u` for unitary `u` and self-adjoint `a`. -/
theorem cfc_unitary_conj (u : unitary A) {a : A} (ha : IsSelfAdjoint a) (f : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ a)) :
    cfc f ((star u : A) * a * u) = (star u : A) * cfc f a * u := by
  have hfun : (⇑(Unitary.conjStarAlgAut ℝ A (star u)) : A → A) = fun x ↦ (star u : A) * x * u := by
    funext x
    exact Unitary.conjStarAlgAut_star_apply u x
  have hcont : Continuous (Unitary.conjStarAlgAut ℝ A (star u)) := by
    rw [hfun]; fun_prop
  have hsa : IsSelfAdjoint ((Unitary.conjStarAlgAut ℝ A (star u)) a) := by
    rw [Unitary.conjStarAlgAut_star_apply]
    exact ha.conjugate' (u : A)
  have h := StarAlgHomClass.map_cfc (S := ℝ) (Unitary.conjStarAlgAut ℝ A (star u)) f a hf hcont ha
    hsa
  rw [Unitary.conjStarAlgAut_star_apply, Unitary.conjStarAlgAut_star_apply] at h
  exact h.symm

end CStar

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {X : Type*}

omit [CompleteSpace H] in
/-- A bounded operator is determined by its matrix in a Hilbert basis. -/
theorem ext_of_entries (b : HilbertBasis X ℂ H) {S T : H →L[ℂ] H}
    (h : ∀ x y, inner ℂ (b x) (S (b y)) = inner ℂ (b x) (T (b y))) : S = T := by
  have hd : Dense ((Submodule.span ℂ (Set.range b) : Submodule ℂ H) : Set H) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
  refine ContinuousLinearMap.ext_on hd ?_
  rintro _ ⟨y, rfl⟩
  apply b.repr.injective
  refine lp.ext (funext fun x ↦ ?_)
  rw [b.repr_apply_apply, b.repr_apply_apply, h]

/-- For a Hilbert basis `b`, a bijection `Φ` and unimodular `c`, there is a unitary `V` with
`V b_x = c_x b_{Φx}`. -/
theorem exists_unitary_of_perm (b : HilbertBasis X ℂ H) (Φ : X ≃ X) (c : X → ℂ)
    (hc : ∀ x, ‖c x‖ = 1) :
    ∃ V : H →L[ℂ] H, V ∈ unitary (H →L[ℂ] H) ∧ ∀ x, V (b x) = c x • b (Φ x) := by
  classical
  have hc0 : ∀ x, c x ≠ 0 := fun x h ↦ by simpa [h] using hc x
  have hcc : ∀ x, conj (c x) * c x = 1 := by
    intro x
    rw [Complex.conj_mul', hc]; simp
  have hv : Orthonormal ℂ fun x ↦ c x • b (Φ x) := by
    rw [orthonormal_iff_ite]
    intro x y
    rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_true, mul_one]
      exact hcc x
    · have : Φ x ≠ Φ y := fun h ↦ hxy (Φ.injective h)
      simp [hxy, this]
  have hsp : ⊤ ≤ (Submodule.span ℂ (Set.range fun x ↦ c x • b (Φ x))).topologicalClosure := by
    rw [← b.dense_span]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨y, rfl⟩
    have hy : b y = (c (Φ.symm y))⁻¹ • (c (Φ.symm y) • b (Φ (Φ.symm y))) := by
      rw [smul_smul, inv_mul_cancel₀ (hc0 _), one_smul, Φ.apply_symm_apply]
    rw [hy]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Φ.symm y, rfl⟩)
  let b' : HilbertBasis X ℂ H := HilbertBasis.mk hv hsp
  let e : H ≃ₗᵢ[ℂ] H := b.repr.trans b'.repr.symm
  refine ⟨((Unitary.linearIsometryEquiv.symm e : unitary (H →L[ℂ] H)) : H →L[ℂ] H),
    (Unitary.linearIsometryEquiv.symm e).2, fun x ↦ ?_⟩
  rw [Unitary.coe_symm_linearIsometryEquiv_apply]
  show b'.repr.symm (b.repr (b x)) = c x • b (Φ x)
  rw [b.repr_self, b'.repr_symm_single, HilbertBasis.coe_mk]

/-- If `[T]_{Φx,Φy} = c_x conj(c_y) [T']_{x,y}` and `V b_x = c_x b_{Φx}`, then `V⋆ T V = T'`. -/
theorem conj_eq_of_entries (b : HilbertBasis X ℂ H) (Φ : X → X) (c : X → ℂ) (hc : ∀ x, ‖c x‖ = 1)
    {V T T' : H →L[ℂ] H} (hV : ∀ x, V (b x) = c x • b (Φ x))
    (hent : ∀ x y, inner ℂ (b (Φ x)) (T (b (Φ y)))
      = c x * conj (c y) * inner ℂ (b x) (T' (b y))) :
    star V * T * V = T' := by
  refine ext_of_entries b fun x y ↦ ?_
  have h1 : conj (c x) * c x = 1 := by rw [Complex.conj_mul', hc]; simp
  have h2 : c y * conj (c y) = 1 := by rw [Complex.mul_conj', hc]; simp
  rw [mul_apply_eq_comp, mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hV, hV,
    map_smul, inner_smul_left, inner_smul_right, hent]
  calc conj (c x) * (c y * (c x * conj (c y) * inner ℂ (b x) (T' (b y))))
      = (conj (c x) * c x) * (c y * conj (c y)) * inner ℂ (b x) (T' (b y)) := by ring
    _ = inner ℂ (b x) (T' (b y)) := by rw [h1, h2, one_mul, one_mul]

/-- **Lemma S2.1, operator level.** If `[T]_{Φx,Φy} = c_x conj(c_y) [T']_{x,y}` for a bijection
`Φ` and unimodular `c`, then `[f(T')]_{x,x} = [f(T)]_{Φx,Φx}` for self-adjoint `T` and `f`
continuous on the spectrum of `T`. -/
theorem diag_cfc_covariant (b : HilbertBasis X ℂ H) (Φ : X ≃ X) (c : X → ℂ) (hc : ∀ x, ‖c x‖ = 1)
    {T T' : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hent : ∀ x y, inner ℂ (b (Φ x)) (T (b (Φ y)))
      = c x * conj (c y) * inner ℂ (b x) (T' (b y)))
    (f : ℝ → ℝ) (hf : ContinuousOn f (spectrum ℝ T)) (x : X) :
    inner ℂ (b x) (cfc f T' (b x)) = inner ℂ (b (Φ x)) (cfc f T (b (Φ x))) := by
  obtain ⟨V, hVu, hV⟩ := exists_unitary_of_perm b Φ c hc
  have hTT : star V * T * V = T' := conj_eq_of_entries b Φ c hc hV hent
  have hcfc := cfc_unitary_conj (⟨V, hVu⟩ : unitary (H →L[ℂ] H)) hT f hf
  have hcfc' : cfc f T' = star V * cfc f T * V := by rw [← hTT]; exact hcfc
  have h1 : conj (c x) * c x = 1 := by rw [Complex.conj_mul', hc]; simp
  rw [hcfc', mul_apply_eq_comp, mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hV, map_smul,
    inner_smul_left, inner_smul_right, ← mul_assoc, h1, one_mul]

end Hilbert

section Labels

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [Fintype ι] in
theorem Label.shift_shift_neg (g : ι → ℂ) (x : Label ι A) : (x.shift g).shift (-g) = x := by
  cases x with
  | mk lay G orb =>
    simp only [Label.shift, Label.mk.injEq, true_and, and_true]
    funext t
    by_cases h : t = lay
    · simp [h]
    · simp [h]

/-- The shift of the labels by `g` as a bijection. -/
def Label.shiftEquiv (g : ι → ℂ) : Label ι A ≃ Label ι A where
  toFun := Label.shift g
  invFun := Label.shift (-g)
  left_inv := Label.shift_shift_neg g
  right_inv x := by
    have := Label.shift_shift_neg (-g) x
    rwa [neg_neg] at this

/-- **Lemma S2.1.** Let bounded self-adjoint operators `T q` have the matrix entries (2.35) in a
Hilbert basis indexed by the labels, and let `g` satisfy the quasi-periodicity `hper` of the
intralayer entries (it holds for `g s` in the reciprocal lattice of layer `s`). Then
`[f(T (q + ∑ g))]_{x,x} = [f(T q)]_{Φx,Φx}`, where `Φ` shifts the labels by `g`. -/
theorem Hopping.diag_cfc_shift (M : Hopping ι A) (b : HilbertBasis (Label ι A) ℂ H)
    (T : ℂ → H →L[ℂ] H) (hT : ∀ q, IsSelfAdjoint (T q))
    (hTent : ∀ q x y, inner ℂ (b x) (T q (b y)) = M.entry q x y) (g : ι → ℂ)
    (hper : ∀ s α β p, M.intra s α β (p - g s)
      = exp (I * dot (g s) (M.τ s α - M.τ s β)) * M.intra s α β p)
    (q : ℂ) (f : ℝ → ℝ) (hf : ContinuousOn f (spectrum ℝ (T q))) (x : Label ι A) :
    inner ℂ (b x) (cfc f (T (q + ∑ t, g t)) (b x))
      = inner ℂ (b (x.shift g)) (cfc f (T q) (b (x.shift g))) := by
  refine diag_cfc_covariant b (Label.shiftEquiv g)
    (fun x ↦ exp (I * dot (g x.lay) (M.τ x.lay x.orb))) (fun x ↦ ?_) (hT q) (fun x y ↦ ?_) f hf x
  · rw [mul_comm]; exact norm_exp_ofReal_mul_I _
  · show inner ℂ (b (x.shift g)) (T q (b (y.shift g))) = _
    rw [hTent, hTent, entry_shift M g q x y hper]
    congr 2
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]

/-- **Lemma S2.1, the unitary.** Under the hypotheses of `Hopping.diag_cfc_shift`, there is a
unitary `V` with `V e_x = e^{ig_s·τ_{sβ}} e_{Φx}` and `V⋆ T(q) V = T(q + ∑ g)`. -/
theorem Hopping.exists_unitary_conj_shift (M : Hopping ι A) (b : HilbertBasis (Label ι A) ℂ H)
    (T : ℂ → H →L[ℂ] H) (hTent : ∀ q x y, inner ℂ (b x) (T q (b y)) = M.entry q x y) (g : ι → ℂ)
    (hper : ∀ s α β p, M.intra s α β (p - g s)
      = exp (I * dot (g s) (M.τ s α - M.τ s β)) * M.intra s α β p) (q : ℂ) :
    ∃ V : H →L[ℂ] H, V ∈ unitary (H →L[ℂ] H)
      ∧ (∀ x, V (b x) = exp (I * dot (g x.lay) (M.τ x.lay x.orb)) • b (x.shift g))
      ∧ star V * T q * V = T (q + ∑ t, g t) := by
  have hc : ∀ x : Label ι A, ‖exp (I * dot (g x.lay) (M.τ x.lay x.orb))‖ = 1 := fun x ↦ by
    rw [mul_comm]; exact norm_exp_ofReal_mul_I _
  obtain ⟨V, hVu, hV⟩ := exists_unitary_of_perm b (Label.shiftEquiv g)
    (fun x ↦ exp (I * dot (g x.lay) (M.τ x.lay x.orb))) hc
  refine ⟨V, hVu, hV, conj_eq_of_entries b (Label.shiftEquiv g) _ hc hV fun x y ↦ ?_⟩
  show inner ℂ (b (x.shift g)) (T q (b (y.shift g))) = _
  rw [hTent, hTent, entry_shift M g q x y hper]
  congr 2
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

/-- **Lemma S2.6.** If the shift by `g` fixes the label `x` (for the labels of sheet `j` this is
the case when only `g j` is nonzero), then `[f(T (q + ∑ g))]_{x,x} = [f(T q)]_{x,x}`. -/
theorem Hopping.diag_cfc_periodic (M : Hopping ι A) (b : HilbertBasis (Label ι A) ℂ H)
    (T : ℂ → H →L[ℂ] H) (hT : ∀ q, IsSelfAdjoint (T q))
    (hTent : ∀ q x y, inner ℂ (b x) (T q (b y)) = M.entry q x y) (g : ι → ℂ)
    (hper : ∀ s α β p, M.intra s α β (p - g s)
      = exp (I * dot (g s) (M.τ s α - M.τ s β)) * M.intra s α β p)
    (q : ℂ) (f : ℝ → ℝ) (hf : ContinuousOn f (spectrum ℝ (T q))) (x : Label ι A)
    (hx : x.shift g = x) :
    inner ℂ (b x) (cfc f (T (q + ∑ t, g t)) (b x)) = inner ℂ (b x) (cfc f (T q) (b x)) := by
  have := M.diag_cfc_shift b T hT hTent g hper q f hf x
  rwa [hx] at this

end Labels

end DosProofs
