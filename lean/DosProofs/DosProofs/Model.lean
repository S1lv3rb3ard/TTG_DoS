import DosProofs.MatrixOp
import DosProofs.WindowOperator
import DosProofs.LatticeTail
import DosProofs.Characters

/-!
# The reciprocal Hamiltonian `Ĥ_q` as a bounded self-adjoint operator

`RModel ι A` collects what equation (2.35) and Assumptions 2.4 and 2.7 give for the reciprocal
Hamiltonian: the reciprocal lattices `Λ t` of the layers (discrete subgroups of the plane: nonzero
vectors have length at least `δ`), bounded intralayer functions `h̃` with the quasi-periodicity
of a lattice Fourier series, interlayer functions `ĥ` with `|c_s c_t ĥ(ξ)| ≤ Ce e^{-γ‖ξ‖}`, and
the hermiticity relations. The same structure describes `Ĥ_q^τ` (other functions `h̃`, `ĥ`).

`M.Lab` is the set of labels `Ω*`: `G_t ∈ Λ t` and the component of the own layer is zero.

* `RModel.schurBound`: the absolute row and column sums of the matrix (2.35) are at most
  `M.CH`, uniformly in `q` (the constant `M` of the proof of Theorem 2.14).
* `RModel.Hhat b q`: the operator `Ĥ_q` in a Hilbert basis `b` indexed by `M.Lab`
  (for instance the standard basis of `ℓ²(Ω*)`); `Hhat_entry`, `norm_Hhat_le`,
  `isSelfAdjoint_Hhat`.
-/

namespace DosProofs

open ComplexConjugate Complex Finset

/-- A finite sum is bounded through an injective coding of its nonzero terms. -/
theorem sum_le_of_code {Y Z : Type*} (f : Y → ℝ) (e : Y → Z) (F : Z → ℝ) {S : ℝ}
    (hF : ∀ u : Finset Z, ∑ z ∈ u, F z ≤ S) (hle : ∀ y, f y ≠ 0 → f y ≤ F (e y))
    (hinj : ∀ y y', f y ≠ 0 → f y' ≠ 0 → e y = e y' → y = y') (s : Finset Y) :
    ∑ y ∈ s, f y ≤ S := by
  classical
  rw [← Finset.sum_filter_ne_zero]
  calc ∑ y ∈ s with f y ≠ 0, f y ≤ ∑ y ∈ s with f y ≠ 0, F (e y) :=
        Finset.sum_le_sum fun y hy ↦ hle y (Finset.mem_filter.mp hy).2
    _ = ∑ z ∈ (s.filter fun y ↦ f y ≠ 0).image e, F z := by
        rw [Finset.sum_image]
        intro y hy y' hy' h
        exact hinj y y' (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hy').2 h
    _ ≤ S := hF _

theorem Label.ext' {ι A : Type*} {x y : Label ι A} (h1 : x.lay = y.lay) (h2 : x.G = y.G)
    (h3 : x.orb = y.orb) : x = y := by
  cases x; cases y; simp_all

/-- The data of the reciprocal Hamiltonian (2.35) under Assumptions 2.4 and 2.7. -/
structure RModel (ι A : Type*) extends Hopping ι A where
  /-- the reciprocal lattice `ℛ_t^*` of layer `t` -/
  Λ : ι → AddSubgroup ℂ
  /-- a lower bound of the length of the nonzero reciprocal lattice vectors -/
  δ : ℝ
  δ_pos : 0 < δ
  sep : ∀ t, ∀ g ∈ Λ t, g ≠ 0 → δ ≤ ‖g‖
  /-- the decay rate `γ₂` of the interlayer functions -/
  γ : ℝ
  γ_pos : 0 < γ
  /-- a bound of the intralayer functions -/
  Ci : ℝ
  /-- the constant of the decay of the interlayer functions -/
  Ce : ℝ
  Ci_nonneg : 0 ≤ Ci
  Ce_nonneg : 0 ≤ Ce
  c_real : ∀ s, conj (c s) = c s
  intra_le : ∀ s α β p, ‖intra s α β p‖ ≤ Ci
  inter_le : ∀ s α t β ξ, ‖c s * c t * inter s α t β ξ‖ ≤ Ce * Real.exp (-(γ * ‖ξ‖))
  intra_herm : ∀ s α β p, intra s β α p = conj (intra s α β p)
  inter_herm : ∀ s α t β ξ, inter t β s α ξ = conj (inter s α t β ξ)
  intra_qp : ∀ s α β p, ∀ g ∈ Λ s,
    intra s α β (p - g) = exp (I * dot g (τ s α - τ s β)) * intra s α β p

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]

/-- The labels `Ω*`: `G_t ∈ ℛ_t^*` for all `t`, and the component of the own layer is zero. -/
abbrev RModel.Lab (M : RModel ι A) : Type _ :=
  {x : Label ι A // (∀ t, x.G t ∈ M.Λ t) ∧ x.G x.lay = 0}

/-- The zero label `(0, jα)`. -/
def RModel.zeroLab (M : RModel ι A) (j : ι) (α : A) : M.Lab :=
  ⟨⟨j, fun _ ↦ 0, α⟩, fun _ ↦ zero_mem _, rfl⟩

/-- The bound `8 e^{γδ/2}/(γδ)²` of the lattice sums `∑_{g ∈ Λ_t} e^{-γ‖p+g‖}`. -/
noncomputable def RModel.latS (M : RModel ι A) : ℝ :=
  8 * Real.exp (M.γ * M.δ / 2) / (M.γ * M.δ) ^ 2

omit [Fintype ι] [DecidableEq ι] in
theorem RModel.latS_nonneg (M : RModel ι A) : 0 ≤ M.latS := by
  unfold RModel.latS
  have := M.γ_pos; have := M.δ_pos
  positivity

omit [Fintype ι] [DecidableEq ι] in
theorem RModel.lattice_sum_le (M : RModel ι A) (t : ι) (p : ℂ) (s : Finset (M.Λ t)) :
    ∑ g ∈ s, Real.exp (-(M.γ * ‖p + (g : ℂ)‖)) ≤ M.latS := by
  refine discrete_sum_finset (fun g : M.Λ t ↦ p + (g : ℂ)) M.δ_pos (fun g g' hne ↦ ?_) M.γ_pos s
  have h1 : p + (g : ℂ) - (p + (g' : ℂ)) = ((g - g' : M.Λ t) : ℂ) := by push_cast; ring
  rw [h1]
  exact M.sep t _ (g - g').2 fun h ↦ hne (by
    exact sub_eq_zero.mp (Subtype.ext h))

/-- The bound of the absolute row sums of `Ĥ_q`, and hence of `‖Ĥ_q‖`. -/
noncomputable def RModel.CH (M : RModel ι A) [Fintype A] : ℝ :=
  Fintype.card A * M.Ci + Fintype.card ι * (Fintype.card A * (M.Ce * M.latS))

theorem RModel.CH_nonneg (M : RModel ι A) [Fintype A] : 0 ≤ M.CH := by
  unfold RModel.CH
  have := M.Ci_nonneg; have := M.Ce_nonneg; have := M.latS_nonneg
  positivity

open Classical in
/-- The modulus of an entry (2.35) is bounded by an intralayer and an interlayer term. -/
theorem RModel.norm_entry_le (M : RModel ι A) (q : ℂ) (x y : Label ι A) :
    ‖M.entry q x y‖ ≤ (if x.lay = y.lay ∧ x.G = y.G then M.Ci else 0)
      + (if x.lay ≠ y.lay ∧ ∀ t, t ≠ x.lay → t ≠ y.lay → y.G t = x.G t then
          M.Ce * Real.exp (-(M.γ * ‖q + y.G x.lay + ∑ t, x.G t‖)) else 0) := by
  unfold Hopping.entry
  by_cases hl : x.lay = y.lay
  · by_cases hG : x.G = y.G
    · simp only [hl, hG, and_self, ite_true, ne_eq, not_true_eq_false, false_and, ite_false,
        add_zero]
      exact M.intra_le _ _ _ _
    · simp [hl, hG]
  · by_cases h3 : ∀ t, t ≠ x.lay → t ≠ y.lay → y.G t = x.G t
    · simp only [hl, ite_false, false_and, zero_add, ne_eq, not_false_eq_true, true_and]
      simp only [eq_true h3, ite_true]
      have hph : ‖exp (I * (dot (y.G x.lay) (M.τ x.lay x.orb)
          - dot (x.G y.lay) (M.τ y.lay y.orb)))‖ = 1 := by
        have := norm_exp_I_mul (dot (y.G x.lay) (M.τ x.lay x.orb)
          - dot (x.G y.lay) (M.τ y.lay y.orb))
        push_cast at this
        exact this
      calc ‖M.c x.lay * M.c y.lay
              * exp (I * (dot (y.G x.lay) (M.τ x.lay x.orb) - dot (x.G y.lay) (M.τ y.lay y.orb)))
              * M.inter x.lay x.orb y.lay y.orb (q + y.G x.lay + ∑ t, x.G t)‖
          = ‖M.c x.lay * M.c y.lay * M.inter x.lay x.orb y.lay y.orb
              (q + y.G x.lay + ∑ t, x.G t)‖ := by
            rw [show ∀ a b e i : ℂ, a * b * e * i = e * (a * b * i) from fun a b e i ↦ by ring,
              norm_mul, hph, one_mul]
        _ ≤ _ := M.inter_le _ _ _ _ _
    · simp [hl, h3]

/-- On the labels `Ω*` the matrix (2.35) is Hermitian. -/
theorem RModel.entry_herm (M : RModel ι A) (q : ℂ) (x y : M.Lab) :
    M.entry q y.1 x.1 = conj (M.entry q x.1 y.1) := by
  classical
  obtain ⟨x, hxΛ, hx0⟩ := x
  obtain ⟨y, hyΛ, hy0⟩ := y
  show M.entry q y x = conj (M.entry q x y)
  unfold Hopping.entry
  by_cases hl : x.lay = y.lay
  · by_cases hG : x.G = y.G
    · simp only [hl, hG, ite_true]
      exact M.intra_herm _ _ _ _
    · have hG' : ¬y.G = x.G := fun h ↦ hG h.symm
      simp [hl, hG, hG']
  · have hl' : ¬y.lay = x.lay := fun h ↦ hl h.symm
    have h3iff : (∀ t, t ≠ y.lay → t ≠ x.lay → x.G t = y.G t)
        ↔ ∀ t, t ≠ x.lay → t ≠ y.lay → y.G t = x.G t :=
      ⟨fun h t h1 h2 ↦ (h t h2 h1).symm, fun h t h1 h2 ↦ (h t h2 h1).symm⟩
    simp only [hl, hl', ite_false, h3iff]
    by_cases h3 : ∀ t, t ≠ x.lay → t ≠ y.lay → y.G t = x.G t
    · simp only [eq_true h3, ite_true]
      have hmom : q + x.G y.lay + ∑ t, y.G t = q + y.G x.lay + ∑ t, x.G t := by
        have hD : ∀ t, y.G t - x.G t
            = (if t = x.lay then y.G x.lay else 0) + (if t = y.lay then -x.G y.lay else 0) := by
          intro t
          by_cases h1 : t = x.lay
          · subst h1
            simp [hx0, hl]
          · by_cases h2 : t = y.lay
            · subst h2
              simp [hy0, h1]
            · simp [h1, h2, h3 t h1 h2]
        have hsum : ∑ t, y.G t - ∑ t, x.G t = y.G x.lay - x.G y.lay := by
          rw [← sum_sub_distrib]
          simp only [hD, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
          ring
        linear_combination hsum
      rw [hmom, map_mul, map_mul, map_mul, M.c_real, M.c_real, ← exp_conj,
        M.inter_herm x.lay x.orb y.lay y.orb]
      have hI : conj (I * ((dot (y.G x.lay) (M.τ x.lay x.orb) : ℂ)
            - (dot (x.G y.lay) (M.τ y.lay y.orb) : ℂ)))
          = I * ((dot (x.G y.lay) (M.τ y.lay y.orb) : ℂ)
            - (dot (y.G x.lay) (M.τ x.lay x.orb) : ℂ)) := by
        simp only [map_mul, map_sub, conj_I, conj_ofReal]
        ring
      rw [hI]
      ring
    · simp only [eq_false h3, ite_false, map_zero]

variable [Fintype A]

/-- The absolute row sums of the matrix (2.35) on `Ω*` are at most `M.CH`. -/
theorem RModel.row_le (M : RModel ι A) (q : ℂ) (x : M.Lab) (s : Finset M.Lab) :
    ∑ y ∈ s, ‖M.entry q x.1 y.1‖ ≤ M.CH := by
  classical
  set f₁ : M.Lab → ℝ := fun y ↦ if x.1.lay = y.1.lay ∧ x.1.G = y.1.G then M.Ci else 0 with hf₁
  set f₂ : M.Lab → ℝ := fun y ↦
    if x.1.lay ≠ y.1.lay ∧ ∀ t, t ≠ x.1.lay → t ≠ y.1.lay → y.1.G t = x.1.G t then
      M.Ce * Real.exp (-(M.γ * ‖q + y.1.G x.1.lay + ∑ t, x.1.G t‖)) else 0 with hf₂
  have h1 : ∑ y ∈ s, f₁ y ≤ Fintype.card A * M.Ci := by
    refine sum_le_of_code f₁ (fun y ↦ y.1.orb) (fun _ ↦ M.Ci) (fun u ↦ ?_) (fun y hy ↦ ?_)
      (fun y y' hy hy' he ↦ ?_) s
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ u) M.Ci_nonneg
    · simp only [hf₁]; split_ifs <;> simp [M.Ci_nonneg]
    · have hy1 : x.1.lay = y.1.lay ∧ x.1.G = y.1.G := by
        by_contra h; exact hy (by simp only [hf₁, eq_false h, ite_false])
      have hy2 : x.1.lay = y'.1.lay ∧ x.1.G = y'.1.G := by
        by_contra h; exact hy' (by simp only [hf₁, eq_false h, ite_false])
      exact Subtype.ext (Label.ext' (hy1.1.symm.trans hy2.1) (hy1.2.symm.trans hy2.2) he)
  have h2 : ∑ y ∈ s, f₂ y ≤ Fintype.card ι * (Fintype.card A * (M.Ce * M.latS)) := by
    refine sum_le_of_code f₂
      (fun y ↦ (y.1.lay, y.1.orb, (⟨y.1.G x.1.lay, y.2.1 _⟩ : M.Λ x.1.lay)))
      (fun z ↦ M.Ce * Real.exp (-(M.γ * ‖(q + ∑ t, x.1.G t) + (z.2.2 : ℂ)‖)))
      (fun u ↦ ?_) (fun y hy ↦ ?_) (fun y y' hy hy' he ↦ ?_) s
    · set img : Finset (M.Λ x.1.lay) := u.image fun z ↦ z.2.2 with himg
      have hsub : u ⊆ (univ : Finset ι) ×ˢ ((univ : Finset A) ×ˢ img) := by
        intro z hz
        simp only [mem_product, mem_univ, true_and, himg, mem_image]
        exact ⟨z, hz, rfl⟩
      refine (sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦
        mul_nonneg M.Ce_nonneg (Real.exp_pos _).le).trans ?_
      rw [sum_product]
      have hin : ∀ t : ι, ∑ z ∈ (univ : Finset A) ×ˢ img,
          M.Ce * Real.exp (-(M.γ * ‖(q + ∑ t, x.1.G t) + (z.2 : ℂ)‖))
          ≤ Fintype.card A * (M.Ce * M.latS) := by
        intro t
        rw [sum_product]
        have hin2 : ∀ β : A, ∑ g ∈ img,
            M.Ce * Real.exp (-(M.γ * ‖(q + ∑ t, x.1.G t) + (g : ℂ)‖)) ≤ M.Ce * M.latS := by
          intro β
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (M.lattice_sum_le _ _ _) M.Ce_nonneg
        calc _ ≤ ∑ _β : A, M.Ce * M.latS := sum_le_sum fun β _ ↦ hin2 β
          _ = Fintype.card A * (M.Ce * M.latS) := by rw [sum_const, nsmul_eq_mul, card_univ]
      calc _ ≤ ∑ _t : ι, (Fintype.card A * (M.Ce * M.latS) : ℝ) := sum_le_sum fun t _ ↦ hin t
        _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]
    · simp only [hf₂]
      split_ifs with h
      · rw [show q + y.1.G x.1.lay + ∑ t, x.1.G t = q + ∑ t, x.1.G t + y.1.G x.1.lay by ring]
      · exact mul_nonneg M.Ce_nonneg (Real.exp_pos _).le
    · have hy1 : x.1.lay ≠ y.1.lay ∧ ∀ t, t ≠ x.1.lay → t ≠ y.1.lay → y.1.G t = x.1.G t := by
        by_contra h; exact hy (by simp only [hf₂, eq_false h, ite_false])
      have hy2 : x.1.lay ≠ y'.1.lay ∧ ∀ t, t ≠ x.1.lay → t ≠ y'.1.lay → y'.1.G t = x.1.G t := by
        by_contra h; exact hy' (by simp only [hf₂, eq_false h, ite_false])
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at he
      obtain ⟨hlay, horb, hGs⟩ := he
      refine Subtype.ext (Label.ext' hlay (funext fun t ↦ ?_) horb)
      by_cases ht1 : t = x.1.lay
      · rw [ht1]; exact hGs
      · by_cases ht2 : t = y.1.lay
        · rw [ht2, y.2.2, hlay, y'.2.2]
        · rw [hy1.2 t ht1 ht2, hy2.2 t ht1 (hlay ▸ ht2)]
  calc ∑ y ∈ s, ‖M.entry q x.1 y.1‖ ≤ ∑ y ∈ s, (f₁ y + f₂ y) :=
        sum_le_sum fun y _ ↦ M.norm_entry_le q x.1 y.1
    _ = ∑ y ∈ s, f₁ y + ∑ y ∈ s, f₂ y := sum_add_distrib
    _ ≤ M.CH := add_le_add h1 h2

/-- The matrix (2.35) on `Ω*` satisfies the hypotheses of the Schur test, uniformly in `q`. -/
theorem RModel.schurBound (M : RModel ι A) (q : ℂ) :
    SchurBound (fun x y : M.Lab ↦ M.entry q x.1 y.1) M.CH := by
  refine ⟨fun x s ↦ M.row_le q x s, fun y s ↦ ?_⟩
  have h := M.row_le q y s
  refine le_trans (le_of_eq (sum_congr rfl fun x _ ↦ ?_)) h
  rw [M.entry_herm q x y, RCLike.norm_conj]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The reciprocal Hamiltonian `Ĥ_q`**: the bounded operator with the matrix (2.35) in a
Hilbert basis `b` indexed by the labels `Ω*`. -/
noncomputable def RModel.Hhat (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (q : ℂ) :
    H →L[ℂ] H :=
  opOfEntries b fun x y ↦ M.entry q x.1 y.1

omit [CompleteSpace H] in
theorem RModel.Hhat_entry (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (q : ℂ) (x y : M.Lab) :
    inner ℂ (b x) (M.Hhat b q (b y)) = M.entry q x.1 y.1 :=
  opOfEntries_entry b M.CH_nonneg (M.schurBound q) x y

omit [CompleteSpace H] in
/-- `‖Ĥ_q‖ ≤ M.CH` for all `q`. -/
theorem RModel.norm_Hhat_le (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (q : ℂ) :
    ‖M.Hhat b q‖ ≤ M.CH :=
  norm_opOfEntries_le b M.CH_nonneg (M.schurBound q)

/-- `Ĥ_q` is self-adjoint. -/
theorem RModel.isSelfAdjoint_Hhat (M : RModel ι A) (b : HilbertBasis M.Lab ℂ H) (q : ℂ) :
    IsSelfAdjoint (M.Hhat b q) :=
  isSelfAdjoint_opOfEntries b M.CH_nonneg (M.schurBound q) fun x y ↦ M.entry_herm q x y

end DosProofs
