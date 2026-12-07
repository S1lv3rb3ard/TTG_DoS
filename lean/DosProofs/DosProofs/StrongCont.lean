import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Strong convergence of operators and of functions of operators

A family `T i` of bounded operators converges strongly to `T₀` along a filter `l` if
`T i v → T₀ v` for every vector `v`.

* `strong_mul`, `strong_pow`, `strong_aeval`: products, powers and polynomials of uniformly
  bounded strongly convergent families converge strongly.
* `strong_of_basis`: for uniformly bounded families, convergence on the vectors of a Hilbert
  basis suffices.
* `strong_cfc`: if `T i` are self-adjoint, `‖T i‖ ≤ C` and `T i → T₀` strongly, then
  `f(T i) → f(T₀)` strongly for every complex function `f` that is continuous on the segment
  `[-C, C]` of the real axis (proof of Proposition 2.3 (ii): polynomial approximation).
-/

namespace DosProofs

open Filter Topology Polynomial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section strong

variable {α : Type*} {l : Filter α}

omit [InnerProductSpace ℂ H] in
/-- Strong convergence of a product. -/
theorem strong_mul [NormedSpace ℂ H] {S T : α → H →L[ℂ] H} {S₀ T₀ : H →L[ℂ] H} {C : ℝ}
    (hC : ∀ i, ‖S i‖ ≤ C) (hS : ∀ v, Tendsto (fun i ↦ S i v) l (𝓝 (S₀ v)))
    (hT : ∀ v, Tendsto (fun i ↦ T i v) l (𝓝 (T₀ v))) (v : H) :
    Tendsto (fun i ↦ (S i * T i) v) l (𝓝 ((S₀ * T₀) v)) := by
  have h1 : Tendsto (fun i ↦ S i (T i v - T₀ v)) l (𝓝 0) := by
    refine squeeze_zero_norm (a := fun i ↦ C * ‖T i v - T₀ v‖) (fun i ↦ ?_) ?_
    · exact ((S i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC i) (norm_nonneg _))
    · have h2 : Tendsto (fun i ↦ T i v - T₀ v) l (𝓝 0) := by
        simpa using (hT v).sub_const (T₀ v)
      simpa using (h2.norm.const_mul C)
  have h3 := h1.add (hS (T₀ v))
  rw [zero_add] at h3
  refine h3.congr fun i ↦ ?_
  simp [map_sub]

omit [InnerProductSpace ℂ H] in
/-- Strong convergence of powers. -/
theorem strong_pow [NormedSpace ℂ H] {T : α → H →L[ℂ] H} {T₀ : H →L[ℂ] H} {C : ℝ}
    (hC : ∀ i, ‖T i‖ ≤ C) (hT : ∀ v, Tendsto (fun i ↦ T i v) l (𝓝 (T₀ v))) (n : ℕ) (v : H) :
    Tendsto (fun i ↦ (T i ^ n) v) l (𝓝 ((T₀ ^ n) v)) := by
  induction n generalizing v with
  | zero => simpa using tendsto_const_nhds
  | succ n ih =>
    simp only [pow_succ']
    exact strong_mul hC hT ih v

omit [InnerProductSpace ℂ H] in
/-- Strong convergence of polynomials. -/
theorem strong_aeval [NormedSpace ℂ H] {T : α → H →L[ℂ] H} {T₀ : H →L[ℂ] H} {C : ℝ}
    (hC : ∀ i, ‖T i‖ ≤ C) (hT : ∀ v, Tendsto (fun i ↦ T i v) l (𝓝 (T₀ v))) (p : ℂ[X]) (v : H) :
    Tendsto (fun i ↦ (aeval (T i) p) v) l (𝓝 ((aeval T₀ p) v)) := by
  simp only [aeval_eq_sum_range, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply]
  exact tendsto_finsetSum _ fun n _ ↦ (strong_pow hC hT n v).const_smul _

/-- For uniformly bounded families, strong convergence on a Hilbert basis suffices. -/
theorem strong_of_basis {X : Type*} (b : HilbertBasis X ℂ H) {T : α → H →L[ℂ] H}
    {T₀ : H →L[ℂ] H} {C : ℝ} (hC : ∀ i, ‖T i‖ ≤ C)
    (hT : ∀ x, Tendsto (fun i ↦ T i (b x)) l (𝓝 (T₀ (b x)))) (v : H) :
    Tendsto (fun i ↦ T i v) l (𝓝 (T₀ v)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hC0 : 0 ≤ C := by
    obtain ⟨i⟩ : Nonempty α := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hl.ne (Filter.filter_eq_bot_of_isEmpty l)
    exact (norm_nonneg _).trans (hC i)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := ε / (2 * (C + ‖T₀‖ + 1)) with hη
  have hden : 0 < 2 * (C + ‖T₀‖ + 1) := by positivity
  have hη0 : 0 < η := div_pos hε hden
  -- a finite combination of basis vectors close to `v`
  obtain ⟨s, hs⟩ : ∃ s : Finset X, ‖∑ x ∈ s, b.repr v x • b x - v‖ < η := by
    have h := (b.hasSum_repr v)
    rw [HasSum, Metric.tendsto_nhds] at h
    obtain ⟨s, hs⟩ := (h η hη0).exists
    exact ⟨s, by rwa [dist_eq_norm] at hs⟩
  set w : H := ∑ x ∈ s, b.repr v x • b x with hw
  have hTw : Tendsto (fun i ↦ T i w) l (𝓝 (T₀ w)) := by
    simp only [hw, map_sum, map_smul]
    exact tendsto_finsetSum _ fun x _ ↦ (hT x).const_smul _
  rw [Metric.tendsto_nhds] at hTw
  filter_upwards [hTw (ε / 2) (by positivity)] with i hi
  rw [dist_eq_norm] at hi ⊢
  have h1 : T i v - T₀ v = T i (v - w) + (T i w - T₀ w) + T₀ (w - v) := by
    simp only [map_sub]; abel
  have h2 : ‖T i (v - w)‖ ≤ C * η := by
    refine ((T i).le_opNorm _).trans (mul_le_mul (hC i) ?_ (norm_nonneg _) hC0)
    rw [norm_sub_rev]; exact hs.le
  have h3 : ‖T₀ (w - v)‖ ≤ ‖T₀‖ * η :=
    (T₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left hs.le (norm_nonneg _))
  have h4 : (C + ‖T₀‖) * η < ε / 2 := by
    rw [hη, ← mul_div_assoc, div_lt_iff₀ hden]
    nlinarith [norm_nonneg T₀]
  calc ‖T i v - T₀ v‖ ≤ ‖T i (v - w)‖ + ‖T i w - T₀ w‖ + ‖T₀ (w - v)‖ := by
        rw [h1]; exact norm_add₃_le
    _ < ε := by nlinarith

end strong

section cfc

variable [CompleteSpace H]

/-- Complex polynomial approximation on a segment of the real axis. -/
theorem exists_complex_polynomial_near (f : ℂ → ℂ) {C : ℝ}
    (hf : ContinuousOn f ((fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-C) C)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], ∀ x ∈ Set.Icc (-C) C, ‖f (x : ℂ) - p.eval (x : ℂ)‖ ≤ ε := by
  have hcomp : ContinuousOn (fun x : ℝ ↦ f (x : ℂ)) (Set.Icc (-C) C) :=
    hf.comp Complex.continuous_ofReal.continuousOn fun x hx ↦ ⟨x, hx, rfl⟩
  obtain ⟨pr, hpr⟩ := exists_polynomial_near_of_continuousOn (-C) C (fun x ↦ (f (x : ℂ)).re)
    (Complex.continuous_re.comp_continuousOn hcomp) (ε / 2) (by positivity)
  obtain ⟨pi, hpi⟩ := exists_polynomial_near_of_continuousOn (-C) C (fun x ↦ (f (x : ℂ)).im)
    (Complex.continuous_im.comp_continuousOn hcomp) (ε / 2) (by positivity)
  refine ⟨pr.map Complex.ofRealHom + Polynomial.C Complex.I * pi.map Complex.ofRealHom,
    fun x hx ↦ ?_⟩
  have he : ∀ q : ℝ[X], (q.map Complex.ofRealHom).eval (x : ℂ) = ((q.eval x : ℝ) : ℂ) := by
    intro q
    rw [eval_map]
    exact Polynomial.eval₂_at_apply Complex.ofRealHom x
  rw [eval_add, eval_mul, eval_C, he, he]
  have h1 : f (x : ℂ) - ((pr.eval x : ℝ) + Complex.I * (pi.eval x : ℝ))
      = (((f (x : ℂ)).re - pr.eval x : ℝ) : ℂ) + Complex.I * (((f (x : ℂ)).im - pi.eval x : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_sub_comm, abs_sub_comm _ (pi.eval x)]
  linarith [hpr x hx, hpi x hx]

/-- The spectrum of a self-adjoint operator of norm at most `C` lies in the segment `[-C, C]`
of the real axis. -/
theorem spectrum_subset_segment {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {C : ℝ}
    (hC : ‖T‖ ≤ C) : spectrum ℂ T ⊆ (fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-C) C := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · rw [spectrum.of_subsingleton]; exact Set.empty_subset _
  intro z hz
  have hz' : z = (z.re : ℂ) := hT.mem_spectrum_eq_re hz
  have hn : ‖z‖ ≤ ‖T‖ := spectrum.norm_le_norm_of_mem hz
  refine ⟨z.re, ?_, hz'.symm⟩
  rw [Set.mem_Icc, ← abs_le]
  rw [hz', Complex.norm_real, Real.norm_eq_abs] at hn
  exact hn.trans hC

/-- `‖f(T)‖ ≤ B` if `|f| ≤ B` on `[-C, C]` and `‖T‖ ≤ C`. -/
theorem norm_cfc_le_of_segment {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {C : ℝ}
    (hC : ‖T‖ ≤ C) (f : ℂ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ x ∈ Set.Icc (-C) C, ‖f (x : ℂ)‖ ≤ B) : ‖cfc f T‖ ≤ B := by
  refine norm_cfc_le hB fun z hz ↦ ?_
  obtain ⟨x, hx, rfl⟩ := spectrum_subset_segment hT hC hz
  exact hf x hx

/-- `‖f(T) - p(T)‖ ≤ ε` if `|f - p| ≤ ε` on `[-C, C]` and `‖T‖ ≤ C`. -/
theorem norm_cfc_sub_aeval_le {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {C : ℝ}
    (hC : ‖T‖ ≤ C) (f : ℂ → ℂ) (hf : ContinuousOn f ((fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-C) C))
    (p : ℂ[X]) {ε : ℝ} (hε : 0 ≤ ε)
    (hp : ∀ x ∈ Set.Icc (-C) C, ‖f (x : ℂ) - p.eval (x : ℂ)‖ ≤ ε) :
    ‖cfc f T - aeval T p‖ ≤ ε := by
  have hsub := spectrum_subset_segment hT hC
  have hN : IsStarNormal T := hT.isStarNormal
  rw [← cfc_polynomial p T, ← cfc_sub f (fun z ↦ p.eval z) T (hf.mono hsub)
    p.continuous.continuousOn]
  refine norm_cfc_le hε fun z hz ↦ ?_
  obtain ⟨x, hx, rfl⟩ := hsub hz
  exact hp x hx

/-- **Strong continuity of the functional calculus.** If the operators `T i` are self-adjoint
with `‖T i‖ ≤ C` and converge strongly to the self-adjoint operator `T₀` with `‖T₀‖ ≤ C`, then
`f(T i)` converges strongly to `f(T₀)` for every `f` continuous on the segment `[-C, C]`. -/
theorem strong_cfc {α : Type*} {l : Filter α} {T : α → H →L[ℂ] H} {T₀ : H →L[ℂ] H} {C : ℝ}
    (hsa : ∀ i, IsSelfAdjoint (T i)) (hsa₀ : IsSelfAdjoint T₀) (hC : ∀ i, ‖T i‖ ≤ C)
    (hC₀ : ‖T₀‖ ≤ C) (hT : ∀ v, Tendsto (fun i ↦ T i v) l (𝓝 (T₀ v))) (f : ℂ → ℂ)
    (hf : ContinuousOn f ((fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-C) C)) (v : H) :
    Tendsto (fun i ↦ cfc f (T i) v) l (𝓝 (cfc f T₀ v)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := ε / (3 * (‖v‖ + 1)) with hη
  have hden : 0 < 3 * (‖v‖ + 1) := by positivity
  have hη0 : 0 < η := div_pos hε hden
  obtain ⟨p, hp⟩ := exists_complex_polynomial_near f hf hη0
  have hpT := strong_aeval hC hT p v
  rw [Metric.tendsto_nhds] at hpT
  filter_upwards [hpT (ε / 3) (by positivity)] with i hi
  rw [dist_eq_norm] at hi ⊢
  have h1 : cfc f (T i) v - cfc f T₀ v
      = (cfc f (T i) - aeval (T i) p) v + (aeval (T i) p v - aeval T₀ p v)
        - (cfc f T₀ - aeval T₀ p) v := by
    simp only [sub_apply]; abel
  have h2 : ‖(cfc f (T i) - aeval (T i) p) v‖ ≤ η * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (norm_cfc_sub_aeval_le (hsa i) (hC i) f hf p hη0.le hp) (norm_nonneg _))
  have h3 : ‖(cfc f T₀ - aeval T₀ p) v‖ ≤ η * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (norm_cfc_sub_aeval_le hsa₀ hC₀ f hf p hη0.le hp) (norm_nonneg _))
  have h4 : η * ‖v‖ < ε / 3 := by
    rw [hη, div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [norm_nonneg v]
  calc ‖cfc f (T i) v - cfc f T₀ v‖
      ≤ ‖(cfc f (T i) - aeval (T i) p) v‖ + ‖aeval (T i) p v - aeval T₀ p v‖
        + ‖(cfc f T₀ - aeval T₀ p) v‖ := by
        rw [h1]; exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ < ε := by linarith

end cfc

end DosProofs
