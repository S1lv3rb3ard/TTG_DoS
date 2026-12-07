import DosProofs.Continuity
import DosProofs.ChebyshevAll

/-!
# Finite propagation and the cutoff error of the Gaussian (proof of Lemma 2.5)

Let `T` be a bounded self-adjoint operator with matrix entries in a Hilbert basis `b`, and let
`w` be a weight on the labels such that `T_{xy} ≠ 0` implies `w x ≤ w y + ρ` (the matrix has
finite range `ρ` with respect to `w`). Let `P` be the projection onto a set `U` of labels that
contains all labels with `w x < w x₀ + L`.

* `pow_proj_apply`: `(P T P)^k e_{x₀} = T^k e_{x₀}` as long as `k ρ < L` (finite propagation).
* `aeval_proj_apply`: the same for polynomials of degree `≤ n` with `n ρ < L`.
* `gauss_diag_proj_sub_le`: for `0 < ε ≤ 1`, `‖T‖ ≤ C` and every `E`,
  `|[δ_ε(E - T)]_{x₀x₀} - [δ_ε(E - P T P)]_{x₀x₀}| ≤ 12 (C + 1) ε⁻² e^{-ε L / (2 ρ (C + 1))}`.
  The proof compares both operators with the same Chebyshev polynomial of degree `< L/ρ`,
  which has the same diagonal entry for `T` and `P T P`.
-/

namespace DosProofs

open Polynomial Finset

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type*}

omit [CompleteSpace H] in
theorem vec_ext (b : HilbertBasis X ℂ H) {v w : H}
    (h : ∀ x, inner ℂ (b x) v = inner ℂ (b x) w) : v = w := by
  apply b.repr.injective
  refine lp.ext (funext fun x ↦ ?_)
  rw [b.repr_apply_apply, b.repr_apply_apply, h]

/-- The vector `v` has its coefficients supported in the set `S` of labels. -/
def SuppIn (b : HilbertBasis X ℂ H) (S : Set X) (v : H) : Prop :=
  ∀ x, x ∉ S → inner ℂ (b x) v = 0

omit [CompleteSpace H] in
theorem SuppIn.basis (b : HilbertBasis X ℂ H) {S : Set X} {x₀ : X} (h : x₀ ∈ S) :
    SuppIn b S (b x₀) := fun _ hx ↦
  b.orthonormal.2 fun e ↦ hx (e ▸ h)

theorem SuppIn.proj_eq (b : HilbertBasis X ℂ H) {S U : Set X} (hSU : S ⊆ U) {v : H}
    (hv : SuppIn b S v) : setProj b U v = v := by
  classical
  refine vec_ext b fun x ↦ ?_
  have h1 := ContinuousLinearMap.adjoint_inner_right (setProj b U) (b x) v
  rw [(setProj_isSelfAdjoint b U).adjoint_eq] at h1
  rw [h1, setProj_apply]
  by_cases hx : x ∈ U
  · simp only [eq_true hx, ite_true]
  · simp only [eq_false hx, ite_false, inner_zero_left]
    exact (hv x fun h ↦ hx (hSU h)).symm

theorem SuppIn.apply (b : HilbertBasis X ℂ H) (T : H →L[ℂ] H) {S S' : Set X}
    (hT : ∀ x y, y ∈ S → inner ℂ (b x) (T (b y)) ≠ 0 → x ∈ S') {v : H} (hv : SuppIn b S v) :
    SuppIn b S' (T v) := by
  intro x hx
  have h := inner_apply_eq_tsum b T x v
  have hz : ∀ y, inner ℂ (b x) (T (b y)) * inner ℂ (b y) v = 0 := by
    intro y
    by_cases hy : y ∈ S
    · have : inner ℂ (b x) (T (b y)) = 0 := by
        by_contra hne; exact hx (hT x y hy hne)
      rw [this, zero_mul]
    · rw [hv y hy, mul_zero]
  simp only [hz] at h
  exact h.unique hasSum_zero

/-- **Finite propagation.** -/
theorem pow_proj_apply (b : HilbertBasis X ℂ H) (T : H →L[ℂ] H) (U : Set X) (w : X → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (x₀ : X)
    (hT : ∀ x y, inner ℂ (b x) (T (b y)) ≠ 0 → w x ≤ w y + ρ) (n : ℕ)
    (hU : ∀ x, w x ≤ w x₀ + n * ρ → x ∈ U) (k : ℕ) (hk : k ≤ n) :
    ((setProj b U * T * setProj b U) ^ k) (b x₀) = (T ^ k) (b x₀)
      ∧ SuppIn b {x | w x ≤ w x₀ + k * ρ} ((T ^ k) (b x₀)) := by
  induction k with
  | zero =>
    refine ⟨by simp, SuppIn.basis b ?_⟩
    show w x₀ ≤ w x₀ + ((0 : ℕ) : ℝ) * ρ
    simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hsub : ∀ m : ℕ, m ≤ n → {x | w x ≤ w x₀ + m * ρ} ⊆ U := fun m hm x hx ↦
      hU x (le_trans hx (by
        have : (m : ℝ) ≤ n := by exact_mod_cast hm
        nlinarith))
    have h3 : SuppIn b {x | w x ≤ w x₀ + ((k + 1 : ℕ) : ℝ) * ρ} (T ((T ^ k) (b x₀))) :=
      h2.apply b T fun x y hy hne ↦ by
        have h4 := hT x y hne
        have h5 : w y ≤ w x₀ + (k : ℝ) * ρ := hy
        show w x ≤ w x₀ + ((k + 1 : ℕ) : ℝ) * ρ
        push_cast
        linarith
    have e1 : ((setProj b U * T * setProj b U) ^ (k + 1)) (b x₀)
        = setProj b U (T (setProj b U (((setProj b U * T * setProj b U) ^ k) (b x₀)))) := by
      rw [pow_succ']; rfl
    have e2 : (T ^ (k + 1)) (b x₀) = T ((T ^ k) (b x₀)) := by
      rw [pow_succ']; rfl
    refine ⟨?_, ?_⟩
    · rw [e1, e2, h1, h2.proj_eq b (hsub k (by omega)), h3.proj_eq b (hsub (k + 1) hk)]
    · rw [e2]; exact h3

/-- Finite propagation for polynomials. -/
theorem aeval_proj_apply (b : HilbertBasis X ℂ H) (T : H →L[ℂ] H) (U : Set X) (w : X → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (x₀ : X)
    (hT : ∀ x y, inner ℂ (b x) (T (b y)) ≠ 0 → w x ≤ w y + ρ) (n : ℕ)
    (hU : ∀ x, w x ≤ w x₀ + n * ρ → x ∈ U) (p : ℝ[X]) (hp : p.natDegree ≤ n) :
    (aeval (setProj b U * T * setProj b U) p) (b x₀) = (aeval T p) (b x₀) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp), aeval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [(pow_proj_apply b T U w hρ x₀ hT n hU i (by
    have := Finset.mem_range.mp hi; omega)).1]

theorem real_spectrum_abs_le {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {C : ℝ} (hC : ‖T‖ ≤ C)
    {x : ℝ} (hx : x ∈ spectrum ℝ T) : |x| ≤ C := by
  have h1 : (x : ℂ) ∈ spectrum ℂ T := by
    have := (spectrum.algebraMap_mem_iff ℂ (a := T) (r := x)).mpr hx
    simpa using this
  obtain ⟨y, hy, hyx⟩ := spectrum_subset_segment hT hC h1
  have : y = x := by
    have h2 : (y : ℂ) = (x : ℂ) := hyx
    exact_mod_cast h2
  subst this
  exact abs_le.mpr hy

/-- **Cutoff error of a diagonal entry of the Gaussian.** If `T` has range `ρ` with respect to
the weight `w` and `U` contains all labels `x` with `w x < w x₀ + L`, then the diagonal entries
at `x₀` of `δ_ε(E - T)` and `δ_ε(E - P_U T P_U)` differ by at most
`12 (C + 1) ε⁻² e^{-ε L / (2 ρ (C + 1))}`, for every `E`. -/
theorem gauss_diag_proj_sub_le (b : HilbertBasis X ℂ H) {T : H →L[ℂ] H} (hsa : IsSelfAdjoint T)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ‖T‖ ≤ C) (U : Set X) (w : X → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (x₀ : X)
    (hT : ∀ x y, inner ℂ (b x) (T (b y)) ≠ 0 → w x ≤ w y + ρ) {L : ℝ} (hL : 0 < L)
    (hU : ∀ x, w x < w x₀ + L → x ∈ U) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (E : ℝ) :
    ‖inner ℂ (b x₀) (cfc (fun x : ℝ ↦ gauss ε (E - x)) T (b x₀))
        - inner ℂ (b x₀)
          (cfc (fun x : ℝ ↦ gauss ε (E - x)) (setProj b U * T * setProj b U) (b x₀))‖
      ≤ 12 * (C + 1) / ε ^ 2 * Real.exp (-(ε * L / (2 * ρ * (C + 1)))) := by
  set Pr := setProj b U with hPr
  set T' := Pr * T * Pr with hT'
  have hC1 : 0 < C + 1 := by linarith
  set s : ℝ := 1 / (C + 1) with hs
  have hs0 : 0 < s := by positivity
  have hsε : s * ε ≤ 1 := by
    rw [hs, one_div, inv_mul_le_iff₀ hC1]; linarith
  have hPsa : IsSelfAdjoint Pr := setProj_isSelfAdjoint b U
  have hsa' : IsSelfAdjoint T' := by
    exact hsa.conjugate_self hPsa
  have hC' : ‖T'‖ ≤ C := by
    have h1 := norm_setProj_le b U
    calc ‖Pr * T * Pr‖ ≤ ‖Pr‖ * ‖T‖ * ‖Pr‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * C * 1 := by gcongr
      _ = C := by ring
  have hspec : ∀ {S : H →L[ℂ] H}, IsSelfAdjoint S → ‖S‖ ≤ C → ∀ x ∈ spectrum ℝ S,
      |s * x| ≤ 1 := by
    intro S hS hSC x hx
    have h1 := real_spectrum_abs_le hS hSC hx
    rw [abs_mul, abs_of_pos hs0, hs, one_div, inv_mul_le_iff₀ hC1]
    linarith
  -- number of Chebyshev terms
  set P : ℕ := ⌈L / ρ⌉₊ with hP
  have hLρ : 0 < L / ρ := div_pos hL hρ
  have hP1 : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hLρ).ne'
  have hPle : L / ρ ≤ P := Nat.le_ceil _
  have hPlt : (P : ℝ) < L / ρ + 1 := Nat.ceil_lt_add_one hLρ.le
  have hPρ : ((P - 1 : ℕ) : ℝ) * ρ < L := by
    rw [Nat.cast_sub hP1, Nat.cast_one]
    have : (P : ℝ) - 1 < L / ρ := by linarith
    calc ((P : ℝ) - 1) * ρ < L / ρ * ρ := mul_lt_mul_of_pos_right this hρ
      _ = L := div_mul_cancel₀ L hρ.ne'
  -- the Chebyshev polynomial has the same diagonal entry for both operators
  have hrange : ∀ x y, inner ℂ (b x) ((s • T) (b y)) ≠ 0 → w x ≤ w y + ρ := by
    intro x y hne
    refine hT x y fun h0 ↦ hne ?_
    rw [smul_apply, ← Complex.coe_smul, inner_smul_right, h0, mul_zero]
  have hU' : ∀ x, w x ≤ w x₀ + ((P - 1 : ℕ) : ℝ) * ρ → x ∈ U := fun x hx ↦
    hU x (by linarith)
  have hsT' : s • T' = Pr * (s • T) * Pr := by
    rw [hT', mul_smul_comm, smul_mul_assoc]
  have hpoly : ∀ n ∈ range P, (aeval (s • T') (Chebyshev.T ℝ n)) (b x₀)
      = (aeval (s • T) (Chebyshev.T ℝ n)) (b x₀) := by
    intro n hn
    rw [hsT']
    refine aeval_proj_apply b (s • T) U w hρ.le x₀ hrange (P - 1) hU' _ ?_
    have := Finset.mem_range.mp hn
    rw [Chebyshev.natDegree_T]
    simp only [Int.natAbs_natCast]
    omega
  set f : ℝ → ℝ := fun x ↦ gauss ε (E - x) with hf
  set Q : (H →L[ℂ] H) → (H →L[ℂ] H) := fun S ↦
    ∑ n ∈ range P, chebCoeff ε s E n • aeval (s • S) (Chebyshev.T ℝ n) with hQ
  have hQeq : Q T' (b x₀) = Q T (b x₀) := by
    simp only [hQ, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [hpoly n hn]
  have hb1 : ‖b x₀‖ = 1 := b.orthonormal.1 x₀
  have key : ∀ {S : H →L[ℂ] H}, IsSelfAdjoint S → ‖S‖ ≤ C →
      ‖inner ℂ (b x₀) ((cfc f S - Q S) (b x₀))‖
        ≤ 6 / (s * ε ^ 2) * Real.exp (-(P * (s * ε) / 2)) := by
    intro S hS hSC
    have h1 := norm_gauss_sub_chebyshev_le_exp hS hε hs0 hsε E (hspec hS hSC) hP1
    calc ‖inner ℂ (b x₀) ((cfc f S - Q S) (b x₀))‖
        ≤ ‖b x₀‖ * ‖(cfc f S - Q S) (b x₀)‖ := norm_inner_le_norm _ _
      _ ≤ ‖b x₀‖ * (‖cfc f S - Q S‖ * ‖b x₀‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖cfc f S - Q S‖ := by rw [hb1]; ring
      _ ≤ _ := h1
  have hsplit : inner ℂ (b x₀) (cfc f T (b x₀)) - inner ℂ (b x₀) (cfc f T' (b x₀))
      = inner ℂ (b x₀) ((cfc f T - Q T) (b x₀)) - inner ℂ (b x₀) ((cfc f T' - Q T') (b x₀)) := by
    simp only [sub_apply, inner_sub_right, hQeq]
    ring
  have hexp : Real.exp (-(P * (s * ε) / 2)) ≤ Real.exp (-(ε * L / (2 * ρ * (C + 1)))) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have e1 : ε * L / (2 * ρ * (C + 1)) = L / ρ * (s * ε) / 2 := by
      rw [hs]; field_simp
    rw [e1]
    have : 0 ≤ s * ε := by positivity
    gcongr
  have hconst : 6 / (s * ε ^ 2) = 6 * (C + 1) / ε ^ 2 := by
    rw [hs]; field_simp
  rw [hsplit]
  calc ‖inner ℂ (b x₀) ((cfc f T - Q T) (b x₀)) - inner ℂ (b x₀) ((cfc f T' - Q T') (b x₀))‖
      ≤ 6 / (s * ε ^ 2) * Real.exp (-(P * (s * ε) / 2))
        + 6 / (s * ε ^ 2) * Real.exp (-(P * (s * ε) / 2)) :=
        (norm_sub_le _ _).trans (add_le_add (key hsa hC) (key hsa' hC'))
    _ = 12 * (C + 1) / ε ^ 2 * Real.exp (-(P * (s * ε) / 2)) := by rw [hconst]; ring
    _ ≤ _ := by
        have : 0 ≤ 12 * (C + 1) / ε ^ 2 := by positivity
        gcongr

end DosProofs
