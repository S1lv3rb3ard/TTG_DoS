import DosProofs.UnitaryCovariance
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Bounded operators from matrices with bounded absolute row and column sums (Schur test)

Let `a : X → X → ℂ` be a matrix whose absolute row sums and absolute column sums are at most `C`
(`SchurBound a C`; the sums are over arbitrary finite sets, which is the same as a bound for the
infinite sums). Then there is a bounded operator `T` on every Hilbert space with a Hilbert basis
`b` indexed by `X` such that `⟨b x, T b y⟩ = a x y`, and `‖T‖ ≤ C`. This is the Schur test used
in the manuscript for `Ĥ_q`, `Ĥ_q^τ` and their difference (proof of Lemma 2.3), in place of the
Riesz-Thorin theorem.

* `exists_op_of_entries`: existence of `T` with `‖T‖ ≤ C`.
* `opOfEntries b a`: the operator with the matrix `a` in the basis `b`.
* `opOfEntries_entry`, `norm_opOfEntries_le`, `isSelfAdjoint_opOfEntries`.
* `inner_apply_eq_tsum`, `entry_mul`: the action of a bounded operator and the entries of a
  product through the matrix.
-/

namespace DosProofs

open ComplexConjugate Finset

variable {X : Type*}

/-- Absolute row sums and absolute column sums at most `C`. -/
def SchurBound (a : X → X → ℂ) (C : ℝ) : Prop :=
  (∀ x (s : Finset X), ∑ y ∈ s, ‖a x y‖ ≤ C) ∧ ∀ y (s : Finset X), ∑ x ∈ s, ‖a x y‖ ≤ C

theorem SchurBound.summable_row {a : X → X → ℂ} {C : ℝ} (h : SchurBound a C) (x : X) :
    Summable fun y ↦ ‖a x y‖ :=
  summable_of_sum_le (fun _ ↦ norm_nonneg _) (h.1 x)

theorem SchurBound.summable_col {a : X → X → ℂ} {C : ℝ} (h : SchurBound a C) (y : X) :
    Summable fun x ↦ ‖a x y‖ :=
  summable_of_sum_le (fun _ ↦ norm_nonneg _) (h.2 y)

theorem SchurBound.tsum_row_le {a : X → X → ℂ} {C : ℝ} (h : SchurBound a C) (x : X) :
    ∑' y, ‖a x y‖ ≤ C :=
  (h.summable_row x).tsum_le_of_sum_le (h.1 x)

theorem SchurBound.mono {a : X → X → ℂ} {C C' : ℝ} (h : SchurBound a C) (hC : C ≤ C') :
    SchurBound a C' :=
  ⟨fun x s ↦ (h.1 x s).trans hC, fun y s ↦ (h.2 y s).trans hC⟩

theorem SchurBound.norm_le {a : X → X → ℂ} {C : ℝ} (h : SchurBound a C) (x y : X) :
    ‖a x y‖ ≤ C := by
  simpa using h.1 x {y}

section l2

local notation "ℓ²X" => lp (fun _ : X ↦ ℂ) 2

private theorem two_toReal : (2 : ENNReal).toReal = 2 := by simp

private theorem norm_apply_le (f : ℓ²X) (y : X) : ‖f y‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm (by norm_num) f y

private theorem summable_sq (f : ℓ²X) : Summable fun y ↦ ‖f y‖ ^ 2 := by
  have h := (lp.hasSum_norm (by rw [two_toReal]; norm_num) f).summable
  simpa only [two_toReal, Real.rpow_two] using h

private theorem tsum_sq (f : ℓ²X) : ∑' y, ‖f y‖ ^ 2 = ‖f‖ ^ 2 := by
  have h := (lp.hasSum_norm (by rw [two_toReal]; norm_num) f).tsum_eq
  simpa only [two_toReal, Real.rpow_two] using h

variable {a : X → X → ℂ} {C : ℝ}

private theorem summable_mul (h : SchurBound a C) (f : ℓ²X) (x : X) :
    Summable fun y ↦ ‖a x y * f y‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
    ((h.summable_row x).mul_right ‖f‖)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_apply_le f y) (norm_nonneg _)

private theorem summable_mul_sq (h : SchurBound a C) (f : ℓ²X) (x : X) :
    Summable fun y ↦ ‖a x y‖ * ‖f y‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun y ↦ ?_)
    ((h.summable_row x).mul_right (‖f‖ ^ 2))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le f y) 2) (norm_nonneg _)

/-- The pointwise Cauchy-Schwarz step of the Schur test:
`|∑_y a_{xy} f_y|² ≤ C ∑_y |a_{xy}| |f_y|²`. -/
private theorem sq_norm_tsum_le (h : SchurBound a C) (f : ℓ²X) (x : X) :
    ‖∑' y, a x y * f y‖ ^ 2 ≤ C * ∑' y, ‖a x y‖ * ‖f y‖ ^ 2 := by
  have hC0 : 0 ≤ C := by simpa using h.1 x ∅
  set S := ∑' y, ‖a x y * f y‖ with hS
  set Q := ∑' y, ‖a x y‖ * ‖f y‖ ^ 2 with hQ
  have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ norm_nonneg _
  have hQ0 : 0 ≤ Q := tsum_nonneg fun _ ↦ by positivity
  have h1 : ‖∑' y, a x y * f y‖ ≤ S := norm_tsum_le_tsum_norm (summable_mul h f x)
  suffices hSQ : S ^ 2 ≤ C * Q from
    (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hSQ
  rcases hC0.eq_or_lt with hC | hC
  · -- `C = 0`: all entries vanish
    have ha : ∀ y, a x y = 0 := fun y ↦ by
      have := h.norm_le x y
      rw [← hC] at this
      exact norm_le_zero_iff.mp this
    have : S = 0 := by simp [hS, ha]
    rw [this, ← hC]; simp
  · -- `S·S ≤ (C Q + A S²/C)/2 ≤ (C Q + S²)/2`
    have hterm : ∀ y, ‖a x y * f y‖ * S
        ≤ C / 2 * (‖a x y‖ * ‖f y‖ ^ 2) + S ^ 2 / (2 * C) * ‖a x y‖ := by
      intro y
      rw [norm_mul]
      have hsq : 0 ≤ (C * ‖f y‖ - S) ^ 2 := sq_nonneg _
      have ha0 : 0 ≤ ‖a x y‖ := norm_nonneg _
      have key : ‖f y‖ * S ≤ C / 2 * ‖f y‖ ^ 2 + S ^ 2 / (2 * C) := by
        rw [show C / 2 * ‖f y‖ ^ 2 + S ^ 2 / (2 * C) = (C ^ 2 * ‖f y‖ ^ 2 + S ^ 2) / (2 * C) by
          field_simp, le_div_iff₀ (by positivity)]
        nlinarith
      calc ‖a x y‖ * ‖f y‖ * S = ‖a x y‖ * (‖f y‖ * S) := by ring
        _ ≤ ‖a x y‖ * (C / 2 * ‖f y‖ ^ 2 + S ^ 2 / (2 * C)) :=
            mul_le_mul_of_nonneg_left key ha0
        _ = _ := by ring
    have hsum1 : Summable fun y ↦ ‖a x y * f y‖ * S := (summable_mul h f x).mul_right S
    have hsum2 : Summable fun y ↦
        C / 2 * (‖a x y‖ * ‖f y‖ ^ 2) + S ^ 2 / (2 * C) * ‖a x y‖ :=
      ((summable_mul_sq h f x).mul_left _).add ((h.summable_row x).mul_left _)
    have h2 := Summable.tsum_le_tsum hterm hsum1 hsum2
    rw [tsum_mul_right, Summable.tsum_add ((summable_mul_sq h f x).mul_left _)
      ((h.summable_row x).mul_left _), tsum_mul_left, tsum_mul_left] at h2
    have h3 : S ^ 2 / (2 * C) * ∑' y, ‖a x y‖ ≤ S ^ 2 / 2 := by
      calc S ^ 2 / (2 * C) * ∑' y, ‖a x y‖ ≤ S ^ 2 / (2 * C) * C :=
            mul_le_mul_of_nonneg_left (h.tsum_row_le x) (by positivity)
        _ = S ^ 2 / 2 := by field_simp
    nlinarith

/-- The finite sums of `|(a f)_x|²` are at most `C² ‖f‖²`. -/
private theorem sum_sq_le (h : SchurBound a C) (f : ℓ²X) (s : Finset X) :
    ∑ x ∈ s, ‖∑' y, a x y * f y‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
  classical
  by_cases hX : IsEmpty X
  · have : s = ∅ := Finset.eq_empty_of_isEmpty s
    subst this
    simp only [sum_empty]; positivity
  rw [not_isEmpty_iff] at hX
  obtain ⟨x0⟩ := hX
  have hC0 : 0 ≤ C := by simpa using h.1 x0 ∅
  calc ∑ x ∈ s, ‖∑' y, a x y * f y‖ ^ 2
      ≤ ∑ x ∈ s, C * ∑' y, ‖a x y‖ * ‖f y‖ ^ 2 := sum_le_sum fun x _ ↦ sq_norm_tsum_le h f x
    _ = C * ∑' y, ∑ x ∈ s, ‖a x y‖ * ‖f y‖ ^ 2 := by
        rw [← mul_sum, Summable.tsum_finsetSum fun x _ ↦ summable_mul_sq h f x]
    _ ≤ C * ∑' y, C * ‖f y‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hC0
        refine Summable.tsum_le_tsum (fun y ↦ ?_)
          (summable_sum fun x _ ↦ summable_mul_sq h f x) ((summable_sq f).mul_left C)
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (h.2 y s) (by positivity)
    _ = (C * ‖f‖) ^ 2 := by rw [tsum_mul_left, tsum_sq]; ring

private theorem memℓp_apply (h : SchurBound a C) (f : ℓ²X) :
    Memℓp (fun x ↦ ∑' y, a x y * f y) 2 := by
  refine memℓp_gen' (C := (C * ‖f‖) ^ 2) fun s ↦ ?_
  simp only [two_toReal, Real.rpow_two]
  exact sum_sq_le h f s

/-- The operator on `ℓ²(X)` with the matrix `a`. -/
private noncomputable def l2Op (h : SchurBound a C) : ℓ²X →L[ℂ] ℓ²X :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ ∑' y, a x y * f y, memℓp_apply h f⟩
      map_add' := fun f g ↦ by
        ext x
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact Summable.tsum_add (summable_mul h f x).of_norm (summable_mul h g x).of_norm
      map_smul' := fun c f ↦ by
        ext x
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← tsum_mul_left]
        exact tsum_congr fun y ↦ by ring }
    C
    (fun f ↦ by
      by_cases hX : IsEmpty X
      · have : ‖(⟨fun x ↦ ∑' y, a x y * f y, memℓp_apply h f⟩ : ℓ²X)‖ = 0 := by
          rw [norm_eq_zero]; ext x; exact (hX.false x).elim
        show ‖(⟨fun x ↦ ∑' y, a x y * f y, memℓp_apply h f⟩ : ℓ²X)‖ ≤ C * ‖f‖
        rw [this]
        have hf : f = 0 := by ext x; exact (hX.false x).elim
        simp [hf]
      rw [not_isEmpty_iff] at hX
      obtain ⟨x0⟩ := hX
      have hC0 : 0 ≤ C := by simpa using h.1 x0 ∅
      refine lp.norm_le_of_forall_sum_le (by rw [two_toReal]; norm_num)
        (mul_nonneg hC0 (norm_nonneg _)) fun s ↦ ?_
      simp only [two_toReal, Real.rpow_two]
      exact sum_sq_le h f s)

private theorem l2Op_apply (h : SchurBound a C) (f : ℓ²X) (x : X) :
    l2Op h f x = ∑' y, a x y * f y := rfl

private theorem norm_l2Op_le (h : SchurBound a C) (hC : 0 ≤ C) : ‖l2Op h‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

end l2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- **Schur test.** A matrix with absolute row and column sums at most `C` is the matrix of a
bounded operator of norm at most `C` in any Hilbert basis indexed by `X`. -/
theorem exists_op_of_entries (b : HilbertBasis X ℂ H) {a : X → X → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : SchurBound a C) :
    ∃ T : H →L[ℂ] H, (∀ x y, inner ℂ (b x) (T (b y)) = a x y) ∧ ‖T‖ ≤ C := by
  classical
  let e : H →L[ℂ] lp (fun _ : X ↦ ℂ) 2 := b.repr.toContinuousLinearEquiv
  let e' : lp (fun _ : X ↦ ℂ) 2 →L[ℂ] H := b.repr.symm.toContinuousLinearEquiv
  refine ⟨e' ∘L l2Op h ∘L e, fun x y ↦ ?_, ?_⟩
  · have h1 : inner ℂ (b x) ((e' ∘L l2Op h ∘L e) (b y))
        = inner ℂ (b.repr (b x)) (l2Op h (b.repr (b y))) := by
      rw [← b.repr.inner_map_map]
      simp [e, e']
    rw [h1, b.repr_self, b.repr_self, lp.inner_single_left, l2Op_apply]
    simp only [inner]
    rw [tsum_eq_single y]
    · simp
    · intro z hz
      have hz0 : (lp.single (E := fun _ : X ↦ ℂ) 2 y (1 : ℂ) : X → ℂ) z = 0 :=
        lp.single_apply_ne 2 y 1 hz
      rw [hz0, mul_zero]
  · calc ‖e' ∘L l2Op h ∘L e‖ ≤ ‖e'‖ * (‖l2Op h‖ * ‖e‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (C * 1) := by
          have he : ‖e‖ ≤ 1 := b.repr.toLinearIsometry.norm_toContinuousLinearMap_le
          have he' : ‖e'‖ ≤ 1 := b.repr.symm.toLinearIsometry.norm_toContinuousLinearMap_le
          exact mul_le_mul he' (mul_le_mul (norm_l2Op_le h hC) he (norm_nonneg _) hC)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = C := by ring

open Classical in
/-- The bounded operator with the matrix `a` in the Hilbert basis `b` (zero if there is none). -/
noncomputable def opOfEntries (b : HilbertBasis X ℂ H) (a : X → X → ℂ) : H →L[ℂ] H :=
  if h : ∃ T : H →L[ℂ] H, ∀ x y, inner ℂ (b x) (T (b y)) = a x y then h.choose else 0

omit [CompleteSpace H] in
theorem opOfEntries_entry (b : HilbertBasis X ℂ H) {a : X → X → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : SchurBound a C) (x y : X) : inner ℂ (b x) (opOfEntries b a (b y)) = a x y := by
  obtain ⟨T, hT, -⟩ := exists_op_of_entries b hC h
  have hex : ∃ T : H →L[ℂ] H, ∀ x y, inner ℂ (b x) (T (b y)) = a x y := ⟨T, hT⟩
  rw [opOfEntries, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec x y

omit [CompleteSpace H] in
theorem norm_opOfEntries_le (b : HilbertBasis X ℂ H) {a : X → X → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : SchurBound a C) : ‖opOfEntries b a‖ ≤ C := by
  obtain ⟨T, hT, hTn⟩ := exists_op_of_entries b hC h
  have : opOfEntries b a = T :=
    ext_of_entries b fun x y ↦ by rw [opOfEntries_entry b hC h, hT]
  rw [this]; exact hTn

/-- A Hermitian matrix gives a self-adjoint operator. -/
theorem isSelfAdjoint_opOfEntries (b : HilbertBasis X ℂ H) {a : X → X → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : SchurBound a C) (hherm : ∀ x y, a y x = conj (a x y)) :
    IsSelfAdjoint (opOfEntries b a) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  refine ext_of_entries b fun x y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, opOfEntries_entry b hC h,
    opOfEntries_entry b hC h, hherm]
  simp

omit [CompleteSpace H] in
/-- An operator is determined by its matrix: uniqueness for `opOfEntries`. -/
theorem eq_opOfEntries (b : HilbertBasis X ℂ H) {a : X → X → ℂ} {T : H →L[ℂ] H}
    (hT : ∀ x y, inner ℂ (b x) (T (b y)) = a x y) : T = opOfEntries b a := by
  have hex : ∃ T : H →L[ℂ] H, ∀ x y, inner ℂ (b x) (T (b y)) = a x y := ⟨T, hT⟩
  refine ext_of_entries b fun x y ↦ ?_
  rw [hT, opOfEntries, dite_eq_left_of_eq_true (eq_true hex)]
  exact (hex.choose_spec x y).symm

/-- The action of a bounded operator through its matrix: `(T v)_x = ∑_y T_{xy} v_y`. -/
theorem inner_apply_eq_tsum (b : HilbertBasis X ℂ H) (T : H →L[ℂ] H) (x : X) (v : H) :
    HasSum (fun y ↦ inner ℂ (b x) (T (b y)) * inner ℂ (b y) v) (inner ℂ (b x) (T v)) := by
  have h := b.hasSum_inner_mul_inner (ContinuousLinearMap.adjoint T (b x)) v
  simp only [ContinuousLinearMap.adjoint_inner_left] at h
  exact h

/-- The entries of a product: `(S T)_{xy} = ∑_z S_{xz} T_{zy}`. -/
theorem entry_mul (b : HilbertBasis X ℂ H) (S T : H →L[ℂ] H) (x y : X) :
    HasSum (fun z ↦ inner ℂ (b x) (S (b z)) * inner ℂ (b z) (T (b y)))
      (inner ℂ (b x) ((S * T) (b y))) :=
  inner_apply_eq_tsum b S x (T (b y))

end DosProofs
