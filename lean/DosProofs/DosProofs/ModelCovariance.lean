import DosProofs.Model

/-!
# Lemma S2.1, Lemma S2.6 and Proposition 2.3 (i), (iii) for the operators `Ĥ_q`

Here `Ĥ_q = M.Hhat b q` is the bounded self-adjoint operator constructed in `DosProofs.Model`
from the matrix (2.35), and `f` is a complex function that is continuous on the spectrum (every
function analytic near the spectrum, in particular every entire function, is of this kind);
`cfc f T` is `f(T)`.

* `cfc_unitary_conj_complex`, `diag_cfc_covariant_complex`: the functional calculus under a
  unitary conjugation, for complex `f`.
* `setProj b U`: the orthogonal projection onto the labels of `U`.
* `RModel.exists_unitary_conj_shift`: **Lemma S2.1**, `V⋆ Ĥ_q V = Ĥ_{q+g_1+g_2+g_3}`.
* `RModel.diag_cfc_eq_zeroLab`: **Lemma S2.1**, the diagonal relation
  `[f(Ĥ_q)]_{(G,jα)} = [f(Ĥ_{q+G_k+G_l})]_{(0,jα)}`.
* `RModel.diag_cfc_periodic`: **Lemma S2.6**, `f_{jα}(q + G) = f_{jα}(q)` for `G ∈ ℛ_j^*`.
* `RModel.HW`, `RModel.HWL`: the truncations `Ĥ_q^{(·,W)}` and `Ĥ_q^{(·,W,L)}`.
* `RModel.diag_cfc_window_shift`: **Proposition 2.3 (i)**, equation (2.88).
* `RModel.diag_cfc_window_cutoff_shift`, `RModel.cutoff_subset_shift`,
  `RModel.shift_subset_cutoff`: **Proposition 2.3 (iii)**, equation (2.91).
-/

namespace DosProofs

open ComplexConjugate Complex Finset

section CStar

variable {B : Type*} [CStarAlgebra B]

/-- `f(u⋆ a u) = u⋆ f(a) u` for unitary `u`, self-adjoint `a` and complex `f`. -/
theorem cfc_unitary_conj_complex (u : unitary B) {a : B} (ha : IsSelfAdjoint a) (f : ℂ → ℂ)
    (hf : ContinuousOn f (spectrum ℂ a)) :
    cfc f ((star u : B) * a * u) = (star u : B) * cfc f a * u := by
  have hfun : (⇑(Unitary.conjStarAlgAut ℂ B (star u)) : B → B) = fun x ↦ (star u : B) * x * u := by
    funext x
    exact Unitary.conjStarAlgAut_star_apply u x
  have hcont : Continuous (Unitary.conjStarAlgAut ℂ B (star u)) := by
    rw [hfun]; fun_prop
  have hsa : IsSelfAdjoint ((Unitary.conjStarAlgAut ℂ B (star u)) a) := by
    rw [Unitary.conjStarAlgAut_star_apply]
    exact ha.conjugate' (u : B)
  have h := StarAlgHomClass.map_cfc (S := ℂ) (Unitary.conjStarAlgAut ℂ B (star u)) f a hf hcont
    ha.isStarNormal hsa.isStarNormal
  rw [Unitary.conjStarAlgAut_star_apply, Unitary.conjStarAlgAut_star_apply] at h
  exact h.symm

end CStar

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {X : Type*}

/-- `diag_cfc_covariant` for complex functions. -/
theorem diag_cfc_covariant_complex (b : HilbertBasis X ℂ H) (Φ : X ≃ X) (c : X → ℂ)
    (hc : ∀ x, ‖c x‖ = 1) {T T' : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hent : ∀ x y, inner ℂ (b (Φ x)) (T (b (Φ y)))
      = c x * conj (c y) * inner ℂ (b x) (T' (b y)))
    (f : ℂ → ℂ) (hf : ContinuousOn f (spectrum ℂ T)) (x : X) :
    inner ℂ (b x) (cfc f T' (b x)) = inner ℂ (b (Φ x)) (cfc f T (b (Φ x))) := by
  obtain ⟨V, hVu, hV⟩ := exists_unitary_of_perm b Φ c hc
  have hTT : star V * T * V = T' := conj_eq_of_entries b Φ c hc hV hent
  have hcfc := cfc_unitary_conj_complex (⟨V, hVu⟩ : unitary (H →L[ℂ] H)) hT f hf
  have hcfc' : cfc f T' = star V * cfc f T * V := by rw [← hTT]; exact hcfc
  have h1 : conj (c x) * c x = 1 := by rw [Complex.conj_mul', hc]; simp
  rw [hcfc', mul_apply_eq_comp, mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hV, map_smul,
    inner_smul_left, inner_smul_right, ← mul_assoc, h1, one_mul]

open Classical in
/-- The orthogonal projection onto the closed span of the basis vectors with labels in `U`. -/
noncomputable def setProj (b : HilbertBasis X ℂ H) (U : Set X) : H →L[ℂ] H :=
  (exists_proj_of_set b fun x ↦ x ∈ U).choose

theorem setProj_isSelfAdjoint (b : HilbertBasis X ℂ H) (U : Set X) :
    IsSelfAdjoint (setProj b U) := by
  classical exact (exists_proj_of_set b fun x ↦ x ∈ U).choose_spec.1

theorem setProj_idem (b : HilbertBasis X ℂ H) (U : Set X) :
    setProj b U * setProj b U = setProj b U := by
  classical exact (exists_proj_of_set b fun x ↦ x ∈ U).choose_spec.2.1

open Classical in
theorem setProj_apply (b : HilbertBasis X ℂ H) (U : Set X) (x : X) :
    setProj b U (b x) = if x ∈ U then b x else 0 :=
  (exists_proj_of_set b fun x ↦ x ∈ U).choose_spec.2.2 x

end Hilbert

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]

/-- The map `Φ` of Lemma S2.1 on the labels `Ω*`, for `g_t ∈ ℛ_t^*`. -/
def RModel.shiftLab (M : RModel ι A) (g : ι → ℂ) (hg : ∀ t, g t ∈ M.Λ t) : M.Lab ≃ M.Lab where
  toFun x := ⟨x.1.shift g, fun t ↦ by
      by_cases ht : t = x.1.lay
      · simp only [Label.shift, ht, ite_true]; exact ht ▸ x.2.1 x.1.lay
      · rw [Label.shift_G_of_ne g x.1 ht]; exact add_mem (x.2.1 t) (hg t),
    by simp only [Label.shift, ite_true]; exact x.2.2⟩
  invFun x := ⟨x.1.shift (-g), fun t ↦ by
      by_cases ht : t = x.1.lay
      · simp only [Label.shift, ht, ite_true]; exact ht ▸ x.2.1 x.1.lay
      · rw [Label.shift_G_of_ne (-g) x.1 ht]; exact add_mem (x.2.1 t) (neg_mem (hg t)),
    by simp only [Label.shift, ite_true]; exact x.2.2⟩
  left_inv x := Subtype.ext (Label.shift_shift_neg g x.1)
  right_inv x := Subtype.ext (by
    have := Label.shift_shift_neg (-g) x.1
    rwa [neg_neg] at this)

omit [Fintype ι] in
@[simp] theorem RModel.shiftLab_coe (M : RModel ι A) (g : ι → ℂ) (hg : ∀ t, g t ∈ M.Λ t)
    (x : M.Lab) : (M.shiftLab g hg x).1 = x.1.shift g := rfl

omit [Fintype ι] in
/-- The zero label is mapped to the label with the components `g`. -/
theorem RModel.shiftLab_zeroLab (M : RModel ι A) (x : M.Lab) :
    M.shiftLab x.1.G x.2.1 (M.zeroLab x.1.lay x.1.orb) = x := by
  refine Subtype.ext (Label.ext' rfl (funext fun t ↦ ?_) rfl)
  by_cases ht : t = x.1.lay
  · simp only [RModel.shiftLab_coe, RModel.zeroLab, Label.shift, ht, ite_true]
    exact x.2.2.symm
  · simp [RModel.zeroLab, Label.shift, ht]

/-- The phase `e^{ig_s·τ_{sβ}}` of the unitary `V` of Lemma S2.1 at the label `x = (G, sβ)`. -/
noncomputable def RModel.phase (M : RModel ι A) (g : ι → ℂ) (x : M.Lab) : ℂ :=
  exp (I * dot (g x.1.lay) (M.τ x.1.lay x.1.orb))

/-- Equation (S2.x) of the proof of Lemma S2.1 on `Ω*`:
`[Ĥ_q]_{Φx,Φy} = e^{ig_s·τ_{sα}} conj(e^{ig_t·τ_{tβ}}) [Ĥ_{q+∑g}]_{x,y}`. -/
theorem RModel.entry_shiftLab (M : RModel ι A) (g : ι → ℂ) (hg : ∀ t, g t ∈ M.Λ t) (q : ℂ)
    (x y : M.Lab) :
    M.entry q (M.shiftLab g hg x).1 (M.shiftLab g hg y).1
      = M.phase g x * conj (M.phase g y) * M.entry (q + ∑ t, g t) x.1 y.1 := by
  unfold RModel.phase
  rw [RModel.shiftLab_coe, RModel.shiftLab_coe,
    entry_shift M.toHopping g q x.1 y.1 fun s α β p ↦ M.intra_qp s α β p (g s) (hg s)]
  congr 2
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

omit [Fintype ι] [DecidableEq ι] in
theorem RModel.norm_phase (M : RModel ι A) (g : ι → ℂ) (x : M.Lab) : ‖M.phase g x‖ = 1 := by
  unfold RModel.phase
  rw [mul_comm]; exact norm_exp_ofReal_mul_I _

variable [Fintype A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Lemma S2.1, equation (S2.x) `Ĥ_{q+g_1+g_2+g_3} = V⋆ Ĥ_q V`.** For `g_t ∈ ℛ_t^*` there is a
unitary `V` with `V e_x = e^{ig_s·τ_{sβ}} e_{Φx}` and `V⋆ Ĥ_q V = Ĥ_{q+∑_t g_t}`. -/
theorem RModel.exists_unitary_conj_shift (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H)
    (g : ι → ℂ) (hg : ∀ t, g t ∈ M.Λ t) (q : ℂ) :
    ∃ V : H →L[ℂ] H, V ∈ unitary (H →L[ℂ] H)
      ∧ (∀ x : M.Lab, V (b x) = M.phase g x • b (M.shiftLab g hg x))
      ∧ star V * M.Hhat b q * V = M.Hhat b (q + ∑ t, g t) := by
  obtain ⟨V, hVu, hV⟩ := exists_unitary_of_perm b (M.shiftLab g hg) (M.phase g) (M.norm_phase g)
  refine ⟨V, hVu, hV,
    conj_eq_of_entries b (M.shiftLab g hg) (M.phase g) (M.norm_phase g) hV fun x y ↦ ?_⟩
  rw [M.Hhat_entry, M.Hhat_entry, M.entry_shiftLab g hg q x y]

/-- **Lemma S2.1 for `f(Ĥ)`**: `[f(Ĥ_{q+∑g})]_{x,x} = [f(Ĥ_q)]_{Φx,Φx}`. -/
theorem RModel.diag_cfc_shift (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (g : ι → ℂ)
    (hg : ∀ t, g t ∈ M.Λ t) (q : ℂ) (f : ℂ → ℂ)
    (hf : ContinuousOn f (spectrum ℂ (M.Hhat b q))) (x : M.Lab) :
    inner ℂ (b x) (cfc f (M.Hhat b (q + ∑ t, g t)) (b x))
      = inner ℂ (b (M.shiftLab g hg x)) (cfc f (M.Hhat b q) (b (M.shiftLab g hg x))) := by
  refine diag_cfc_covariant_complex b (M.shiftLab g hg) (M.phase g) (M.norm_phase g)
    (M.isSelfAdjoint_Hhat b q) (fun x y ↦ ?_) f hf x
  rw [M.Hhat_entry, M.Hhat_entry, M.entry_shiftLab g hg q x y]

/-- **Lemma S2.1, equation (S2.x) (covdiag).** For every label `(G, jα)` and every `f` that is
continuous on the spectrum of `Ĥ_q`: `[f(Ĥ_q)]_{(G,jα)} = [f(Ĥ_{q+G_k+G_l})]_{(0,jα)}`. -/
theorem RModel.diag_cfc_eq_zeroLab (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (q : ℂ)
    (f : ℂ → ℂ) (hf : ContinuousOn f (spectrum ℂ (M.Hhat b q))) (x : M.Lab) :
    inner ℂ (b x) (cfc f (M.Hhat b q) (b x))
      = inner ℂ (b (M.zeroLab x.1.lay x.1.orb))
          (cfc f (M.Hhat b (q + ∑ t, x.1.G t)) (b (M.zeroLab x.1.lay x.1.orb))) := by
  have h := M.diag_cfc_shift b x.1.G x.2.1 q f hf (M.zeroLab x.1.lay x.1.orb)
  rw [M.shiftLab_zeroLab x] at h
  exact h.symm

/-- **Lemma S2.6.** The function `f_{jα}(q) = [f(Ĥ_q)]_{(0,jα)}` is `ℛ_j^*`-periodic. -/
theorem RModel.diag_cfc_periodic (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (j : ι) (α : A)
    (G : ℂ) (hG : G ∈ M.Λ j) (q : ℂ) (f : ℂ → ℂ)
    (hf : ContinuousOn f (spectrum ℂ (M.Hhat b q))) :
    inner ℂ (b (M.zeroLab j α)) (cfc f (M.Hhat b (q + G)) (b (M.zeroLab j α)))
      = inner ℂ (b (M.zeroLab j α)) (cfc f (M.Hhat b q) (b (M.zeroLab j α))) := by
  set g : ι → ℂ := fun t ↦ if t = j then G else 0 with hgdef
  have hg : ∀ t, g t ∈ M.Λ t := fun t ↦ by
    by_cases ht : t = j
    · simp only [hgdef, ht, ite_true]; exact hG
    · simp only [hgdef, ht, ite_false]; exact zero_mem _
  have hsum : ∑ t, g t = G := by simp [hgdef]
  have hfix : M.shiftLab g hg (M.zeroLab j α) = M.zeroLab j α := by
    refine Subtype.ext (Label.ext' rfl (funext fun t ↦ ?_) rfl)
    by_cases ht : t = j
    · simp [RModel.zeroLab, Label.shift, ht]
    · simp [RModel.zeroLab, Label.shift, ht, hgdef]
  have h := M.diag_cfc_shift b g hg q f hf (M.zeroLab j α)
  rwa [hsum, hfix] at h

/-- The window `𝒲^*(q, W)` of (2.57), with the valley point `Kt` of the unrotated layer. -/
def RModel.window (M : RModel ι A) (θ : ι → ℝ) (Kt : ℂ) (W : ℝ) (q : ℂ) : Set M.Lab :=
  {x | ‖zeta θ q Kt x.1‖ < W}

/-- The set `ℒ^*(L)`: all components shorter than `L`. -/
def RModel.cutoff (M : RModel ι A) (L : ℝ) : Set M.Lab :=
  {x | ∀ t, ‖x.1.G t‖ < L}

/-- `Ĥ_q^{(·,W)} = P_W(q) Ĥ_q P_W(q)`. -/
noncomputable def RModel.HW (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (θ : ι → ℝ) (Kt : ℂ)
    (W : ℝ) (q : ℂ) : H →L[ℂ] H :=
  setProj b (M.window θ Kt W q) * M.Hhat b q * setProj b (M.window θ Kt W q)

/-- `Ĥ_q^{(·,W,L)} = P_L Ĥ_q^{(·,W)} P_L`. -/
noncomputable def RModel.HWL (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (θ : ι → ℝ) (Kt : ℂ)
    (W L : ℝ) (q : ℂ) : H →L[ℂ] H :=
  setProj b (M.cutoff L) * M.HW b θ Kt W q * setProj b (M.cutoff L)

theorem RModel.isSelfAdjoint_HW (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (θ : ι → ℝ)
    (Kt : ℂ) (W : ℝ) (q : ℂ) : IsSelfAdjoint (M.HW b θ Kt W q) :=
  (M.isSelfAdjoint_Hhat b q).conjugate_self (setProj_isSelfAdjoint b _)

theorem RModel.isSelfAdjoint_HWL (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (θ : ι → ℝ)
    (Kt : ℂ) (W L : ℝ) (q : ℂ) : IsSelfAdjoint (M.HWL b θ Kt W L q) :=
  (M.isSelfAdjoint_HW b θ Kt W q).conjugate_self (setProj_isSelfAdjoint b _)

/-- The relation of the entries for the window-truncated operators. -/
theorem RModel.entry_HW_shift (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (θ : ι → ℝ)
    (Kt : ℂ) (W : ℝ) (w : ι → ℂ) (hw : ∑ t, w t = 0) (hg : ∀ t, rot (θ t) (w t) ∈ M.Λ t)
    (q : ℂ) (x y : M.Lab) :
    inner ℂ (b (M.shiftLab _ hg x)) (M.HW b θ Kt W q (b (M.shiftLab _ hg y)))
      = M.phase (fun t ↦ rot (θ t) (w t)) x * conj (M.phase (fun t ↦ rot (θ t) (w t)) y)
        * inner ℂ (b x) (M.HW b θ Kt W (q + ∑ t, rot (θ t) (w t)) (b y)) := by
  classical
  refine entries_proj b (M.shiftLab _ hg) (M.phase fun t ↦ rot (θ t) (w t))
    (setProj_isSelfAdjoint b _) (setProj_isSelfAdjoint b _)
    (fun x ↦ x ∈ M.window θ Kt W q)
    (fun x ↦ x ∈ M.window θ Kt W (q + ∑ t, rot (θ t) (w t)))
    (setProj_apply b _) (setProj_apply b _)
    (fun x ↦ mem_window_shift θ q Kt w hw W x.1) (fun x y ↦ ?_) x y
  rw [M.Hhat_entry, M.Hhat_entry, M.entry_shiftLab _ hg q x y]

/-- **Proposition 2.3 (i), equation (2.88).** Let `g_t = Rot(θ_t) w_t ∈ ℛ_t^*` with
`∑_t w_t = 0`, `G = ∑_t g_t`, and let `Φ` be the shift of the labels by `g`. Then
`[f(Ĥ_{q+G}^{(·,W)})]_{x,x} = [f(Ĥ_q^{(·,W)})]_{Φx,Φx}`. In the manuscript `w_j = -Bn`,
`w_k = Bn`, `w_l = 0`, `G = (B_k - B_j)n` and `x = (0, jα)`, so that `Φx` is the label `Gα`. -/
theorem RModel.diag_cfc_window_shift (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (θ : ι → ℝ)
    (Kt : ℂ) (W : ℝ) (w : ι → ℂ) (hw : ∑ t, w t = 0) (hg : ∀ t, rot (θ t) (w t) ∈ M.Λ t)
    (q : ℂ) (f : ℂ → ℂ) (hf : ContinuousOn f (spectrum ℂ (M.HW b θ Kt W q))) (x : M.Lab) :
    inner ℂ (b x) (cfc f (M.HW b θ Kt W (q + ∑ t, rot (θ t) (w t))) (b x))
      = inner ℂ (b (M.shiftLab _ hg x)) (cfc f (M.HW b θ Kt W q) (b (M.shiftLab _ hg x))) :=
  diag_cfc_covariant_complex b (M.shiftLab _ hg) (M.phase fun t ↦ rot (θ t) (w t))
    (M.norm_phase _) (M.isSelfAdjoint_HW b θ Kt W q) (M.entry_HW_shift b θ Kt W w hw hg q) f hf x

/-- **Proposition 2.3 (iii), equation (2.91).** With `P̃_L` the orthogonal projection onto the
labels `x` such that `Φx ∈ ℒ^*(L)`:
`[f(P̃_L Ĥ_{q+G}^{(·,W)} P̃_L)]_{x,x} = [f(Ĥ_q^{(·,W,L)})]_{Φx,Φx}`. -/
theorem RModel.diag_cfc_window_cutoff_shift (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H)
    (θ : ι → ℝ) (Kt : ℂ) (W L : ℝ) (w : ι → ℂ) (hw : ∑ t, w t = 0)
    (hg : ∀ t, rot (θ t) (w t) ∈ M.Λ t) (q : ℂ) (f : ℂ → ℂ)
    (hf : ContinuousOn f (spectrum ℂ (M.HWL b θ Kt W L q))) (x : M.Lab) :
    inner ℂ (b x) (cfc f (setProj b {y | M.shiftLab _ hg y ∈ M.cutoff L}
        * M.HW b θ Kt W (q + ∑ t, rot (θ t) (w t))
        * setProj b {y | M.shiftLab _ hg y ∈ M.cutoff L}) (b x))
      = inner ℂ (b (M.shiftLab _ hg x)) (cfc f (M.HWL b θ Kt W L q) (b (M.shiftLab _ hg x))) := by
  classical
  refine diag_cfc_covariant_complex b (M.shiftLab _ hg) (M.phase fun t ↦ rot (θ t) (w t))
    (M.norm_phase _) (M.isSelfAdjoint_HWL b θ Kt W L q) (fun x y ↦ ?_) f hf x
  exact entries_proj b (M.shiftLab _ hg) (M.phase fun t ↦ rot (θ t) (w t))
    (setProj_isSelfAdjoint b _) (setProj_isSelfAdjoint b _)
    (fun x ↦ x ∈ M.cutoff L) (fun y ↦ y ∈ {y | M.shiftLab _ hg y ∈ M.cutoff L})
    (setProj_apply b _) (setProj_apply b _) (fun x ↦ Iff.rfl)
    (M.entry_HW_shift b θ Kt W w hw hg q) x y

omit [Fintype ι] [Fintype A] in
/-- **Proposition 2.3 (iii), first inclusion**: `ℒ^*(L - ℓ) ⊆ {x : Φx ∈ ℒ^*(L)}` if all
`‖g_t‖ ≤ ℓ`. -/
theorem RModel.cutoff_subset_shift (M : RModel ι A) (g : ι → ℂ) (hg : ∀ t, g t ∈ M.Λ t)
    (ℓ L : ℝ) (hgl : ∀ t, ‖g t‖ ≤ ℓ) (hℓ : 0 ≤ ℓ) :
    M.cutoff (L - ℓ) ⊆ {y | M.shiftLab g hg y ∈ M.cutoff L} :=
  fun x hx t ↦ shift_lt_of_lt g ℓ L hgl hℓ x.1 hx t

omit [Fintype ι] [Fintype A] in
/-- **Proposition 2.3 (iii), second inclusion**: `{x : Φx ∈ ℒ^*(L)} ⊆ ℒ^*(L + ℓ)`. -/
theorem RModel.shift_subset_cutoff (M : RModel ι A) (g : ι → ℂ) (hg : ∀ t, g t ∈ M.Λ t)
    (ℓ L : ℝ) (hgl : ∀ t, ‖g t‖ ≤ ℓ) (hℓ : 0 ≤ ℓ) :
    {y | M.shiftLab g hg y ∈ M.cutoff L} ⊆ M.cutoff (L + ℓ) :=
  fun x hx t ↦ lt_of_shift_lt g ℓ L hgl hℓ x.1 hx t

end DosProofs
