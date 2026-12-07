import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import DosProofs.UnitaryCovariance
import DosProofs.Window

/-!
# Proposition 2.3 (i) and (iii) at the operator level

For a Hilbert basis `b` indexed by `X` and a set `S ⊂ X` (given by a predicate), the orthogonal
projection onto the closed span of `{b x : x ∈ S}` is a self-adjoint idempotent `P` with
`P b_x = b_x` for `x ∈ S` and `P b_x = 0` otherwise (`exists_proj_of_set`). The entries of
`P T P` are those of `T` on `S × S` and zero elsewhere (`inner_proj_mul_mul`).

* `Hopping.diag_cfc_window_shift`: **Proposition 2.3 (i)**, equation (2.88):
  `[f(Ĥ_{q+G}^{(τ,W)})]_{x,x} = [f(Ĥ_q^{(τ,W)})]_{Φx,Φx}` with `Ĥ_q^{(τ,W)} = P_W(q) Ĥ_q P_W(q)`.
* `Hopping.diag_cfc_window_cutoff_shift`: **Proposition 2.3 (iii)**, equation (2.91):
  `[f(P̃_L Ĥ_{q+G}^{(τ,W)} P̃_L)]_{x,x} = [f(P_L Ĥ_q^{(τ,W)} P_L)]_{Φx,Φx}`, where `P̃_L` is the
  projection onto the labels `x` with `Φx ∈ ℒ^*(L)`. The inclusions for this set of labels are
  `shift_lt_of_lt` and `lt_of_shift_lt` of `DosProofs.Window`.

The operators `T q` are bounded self-adjoint operators with the entries (2.35) in the basis; the
statements hold for every real function `f` that is continuous on the spectrum.
-/

namespace DosProofs

open ComplexConjugate Complex Finset

section Proj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {X : Type*}

/-- The orthogonal projection onto the labels `x` with `p x`. -/
theorem exists_proj_of_set (b : HilbertBasis X ℂ H) (p : X → Prop) [DecidablePred p] :
    ∃ P : H →L[ℂ] H, IsSelfAdjoint P ∧ P * P = P
      ∧ ∀ x, P (b x) = if p x then b x else 0 := by
  set K : Submodule ℂ H := (Submodule.span ℂ (b '' {x | p x})).topologicalClosure with hK
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine ⟨K.starProjection, isSelfAdjoint_starProjection K, K.isIdempotentElem_starProjection,
    fun x ↦ ?_⟩
  by_cases hx : p x
  · simp only [hx, ite_true]
    exact Submodule.starProjection_eq_self_iff.mpr
      (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_image_of_mem b hx)))
  · simp only [hx, ite_false]
    refine K.starProjection_apply_eq_zero_iff.mpr ?_
    have hle : K ≤ (ℂ ∙ b x)ᗮ := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (Submodule.isClosed_orthogonal _)
      rintro _ ⟨y, hy, rfl⟩
      have hne : x ≠ y := fun h ↦ hx (h ▸ hy)
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (b.orthonormal.2 hne)
    rw [Submodule.mem_orthogonal']
    intro u hu
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hu)

/-- The entries of `P T P` for the projection `P` onto the labels with `p`. -/
theorem inner_proj_mul_mul (b : HilbertBasis X ℂ H) {T P : H →L[ℂ] H}
    (hP : IsSelfAdjoint P) (p : X → Prop) [DecidablePred p]
    (hPb : ∀ x, P (b x) = if p x then b x else 0) (x y : X) :
    inner ℂ (b x) ((P * T * P) (b y))
      = if p x ∧ p y then inner ℂ (b x) (T (b y)) else 0 := by
  have hadj : ContinuousLinearMap.adjoint P = P := ContinuousLinearMap.isSelfAdjoint_iff'.mp hP
  have h1 : ∀ u v : H, inner ℂ u (P v) = inner ℂ (P u) v := fun u v ↦ by
    have := ContinuousLinearMap.adjoint_inner_right P u v
    rwa [hadj] at this
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h1, hPb, hPb]
  by_cases hx : p x <;> by_cases hy : p y <;> simp [hx, hy]

/-- The relation of the entries passes to the truncated operators. -/
theorem entries_proj (b : HilbertBasis X ℂ H) (Φ : X → X) (c : X → ℂ) {T T' P P' : H →L[ℂ] H}
    (hP : IsSelfAdjoint P) (hP' : IsSelfAdjoint P') (p p' : X → Prop) [DecidablePred p]
    [DecidablePred p'] (hPb : ∀ x, P (b x) = if p x then b x else 0)
    (hP'b : ∀ x, P' (b x) = if p' x then b x else 0) (hS : ∀ x, p (Φ x) ↔ p' x)
    (hent : ∀ x y, inner ℂ (b (Φ x)) (T (b (Φ y)))
      = c x * conj (c y) * inner ℂ (b x) (T' (b y))) (x y : X) :
    inner ℂ (b (Φ x)) ((P * T * P) (b (Φ y)))
      = c x * conj (c y) * inner ℂ (b x) ((P' * T' * P') (b y)) := by
  rw [inner_proj_mul_mul b hP p hPb, inner_proj_mul_mul b hP' p' hP'b]
  simp only [hS, hent]
  split_ifs <;> simp

end Proj

section Labels

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Proposition 2.3 (i), equation (2.88).** Let `T q` be bounded self-adjoint operators with the
entries (2.35), let `P q` be the orthogonal projection onto the labels of the window at `q`, and
let `g t = Rot(θ_t) w_t` with `∑_t w_t = 0` satisfy the quasi-periodicity `hper`. Then, with
`G = ∑_t g t` and `Φ` the shift of the labels by `g`,
`[f(P(q+G) T(q+G) P(q+G))]_{x,x} = [f(P(q) T(q) P(q))]_{Φx,Φx}`. -/
theorem Hopping.diag_cfc_window_shift (M : Hopping ι A) (b : HilbertBasis (Label ι A) ℂ H)
    (T : ℂ → H →L[ℂ] H) (hT : ∀ q, IsSelfAdjoint (T q))
    (hTent : ∀ q x y, inner ℂ (b x) (T q (b y)) = M.entry q x y)
    (θ : ι → ℝ) (Kt : ℂ) (W : ℝ) (P : ℂ → H →L[ℂ] H) (hP : ∀ q, IsSelfAdjoint (P q))
    (hPb : ∀ q x, P q (b x) = if ‖zeta θ q Kt x‖ < W then b x else 0)
    (w : ι → ℂ) (hw : ∑ t, w t = 0)
    (hper : ∀ s α β p, M.intra s α β (p - rot (θ s) (w s))
      = exp (I * dot (rot (θ s) (w s)) (M.τ s α - M.τ s β)) * M.intra s α β p)
    (q : ℂ) (f : ℝ → ℝ) (hf : ContinuousOn f (spectrum ℝ (P q * T q * P q))) (x : Label ι A) :
    inner ℂ (b x) (cfc f (P (q + ∑ t, rot (θ t) (w t)) * T (q + ∑ t, rot (θ t) (w t))
        * P (q + ∑ t, rot (θ t) (w t))) (b x))
      = inner ℂ (b (x.shift fun t ↦ rot (θ t) (w t)))
          (cfc f (P q * T q * P q) (b (x.shift fun t ↦ rot (θ t) (w t)))) := by
  set g : ι → ℂ := fun t ↦ rot (θ t) (w t) with hg
  refine diag_cfc_covariant b (Label.shiftEquiv g)
    (fun x ↦ exp (I * dot (g x.lay) (M.τ x.lay x.orb))) (fun x ↦ ?_)
    ((hT q).conjugate_self (hP q)) (fun x y ↦ ?_) f hf x
  · rw [mul_comm]; exact norm_exp_ofReal_mul_I _
  · refine entries_proj b (Label.shiftEquiv g)
      (fun x ↦ exp (I * dot (g x.lay) (M.τ x.lay x.orb))) (hP q) (hP _) (fun x ↦ ‖zeta θ q Kt x‖ < W)
      (fun x ↦ ‖zeta θ (q + ∑ t, g t) Kt x‖ < W) (hPb q) (hPb _)
      (fun x ↦ mem_window_shift θ q Kt w hw W x) (fun x y ↦ ?_) x y
    show inner ℂ (b (x.shift g)) (T q (b (y.shift g))) = _
    rw [hTent, hTent, entry_shift M g q x y hper]
    congr 2
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]

/-- **Proposition 2.3 (iii), equation (2.91).** In addition to the setting of
`Hopping.diag_cfc_window_shift`, let `PL` be the orthogonal projection onto the labels with all
components shorter than `L`, and `PLt` the orthogonal projection onto the labels `x` such that
all components of `Φx` are shorter than `L`. Then
`[f(PLt P(q+G) T(q+G) P(q+G) PLt)]_{x,x} = [f(PL P(q) T(q) P(q) PL)]_{Φx,Φx}`. -/
theorem Hopping.diag_cfc_window_cutoff_shift (M : Hopping ι A)
    (b : HilbertBasis (Label ι A) ℂ H)
    (T : ℂ → H →L[ℂ] H) (hT : ∀ q, IsSelfAdjoint (T q))
    (hTent : ∀ q x y, inner ℂ (b x) (T q (b y)) = M.entry q x y)
    (θ : ι → ℝ) (Kt : ℂ) (W : ℝ) (P : ℂ → H →L[ℂ] H) (hP : ∀ q, IsSelfAdjoint (P q))
    (hPb : ∀ q x, P q (b x) = if ‖zeta θ q Kt x‖ < W then b x else 0)
    (w : ι → ℂ) (hw : ∑ t, w t = 0)
    (hper : ∀ s α β p, M.intra s α β (p - rot (θ s) (w s))
      = exp (I * dot (rot (θ s) (w s)) (M.τ s α - M.τ s β)) * M.intra s α β p)
    (L : ℝ) (PL PLt : H →L[ℂ] H) (hPL : IsSelfAdjoint PL) (hPLt : IsSelfAdjoint PLt)
    (hPLb : ∀ x, PL (b x) = if ∀ t, ‖x.G t‖ < L then b x else 0)
    (hPLtb : ∀ x, PLt (b x)
      = if ∀ t, ‖(x.shift fun t ↦ rot (θ t) (w t)).G t‖ < L then b x else 0)
    (q : ℂ) (f : ℝ → ℝ) (hf : ContinuousOn f (spectrum ℝ (PL * (P q * T q * P q) * PL)))
    (x : Label ι A) :
    inner ℂ (b x) (cfc f (PLt * (P (q + ∑ t, rot (θ t) (w t)) * T (q + ∑ t, rot (θ t) (w t))
        * P (q + ∑ t, rot (θ t) (w t))) * PLt) (b x))
      = inner ℂ (b (x.shift fun t ↦ rot (θ t) (w t)))
          (cfc f (PL * (P q * T q * P q) * PL) (b (x.shift fun t ↦ rot (θ t) (w t)))) := by
  set g : ι → ℂ := fun t ↦ rot (θ t) (w t) with hg
  refine diag_cfc_covariant b (Label.shiftEquiv g)
    (fun x ↦ exp (I * dot (g x.lay) (M.τ x.lay x.orb))) (fun x ↦ ?_)
    (((hT q).conjugate_self (hP q)).conjugate_self hPL) (fun x y ↦ ?_) f hf x
  · rw [mul_comm]; exact norm_exp_ofReal_mul_I _
  · refine entries_proj b (Label.shiftEquiv g)
      (fun x ↦ exp (I * dot (g x.lay) (M.τ x.lay x.orb))) hPL hPLt (fun x ↦ ∀ t, ‖x.G t‖ < L)
      (fun x ↦ ∀ t, ‖(x.shift g).G t‖ < L) hPLb hPLtb (fun x ↦ Iff.rfl) (fun x y ↦ ?_) x y
    refine entries_proj b (Label.shiftEquiv g)
      (fun x ↦ exp (I * dot (g x.lay) (M.τ x.lay x.orb))) (hP q) (hP _) (fun x ↦ ‖zeta θ q Kt x‖ < W)
      (fun x ↦ ‖zeta θ (q + ∑ t, g t) Kt x‖ < W) (hPb q) (hPb _)
      (fun x ↦ mem_window_shift θ q Kt w hw W x) (fun x y ↦ ?_) x y
    show inner ℂ (b (x.shift g)) (T q (b (y.shift g))) = _
    rw [hTent, hTent, entry_shift M g q x y hper]
    congr 2
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]

end Labels

end DosProofs
