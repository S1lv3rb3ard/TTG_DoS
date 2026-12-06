import DosProofs.Model
import DosProofs.GaussPert

/-!
# The reciprocal Hamiltonian built from the hopping data, and the `τ`-truncation (Lemma 2.3)

`TBData ι A` is the tight-binding data of Section 2: for every layer `t` a lattice basis
`a₁ t, a₂ t` of `ℛ_t` and the dual basis `b₁ t, b₂ t` of `ℛ_t^*` (`a_i · b_j = 2π δ_ij`), the
orbital shifts `τ_{tα}`, intralayer hopping coefficients `(h_{tβ}^{tα})_R` with
`|h_R| ≤ C e^{-γ₁‖R‖}` and Fourier transforms `ĥ` of the interlayer hopping functions with
`|ĥ(ξ)| ≤ C e^{-γ₂‖ξ‖}` (Assumption 2.4), and the hermiticity relations (Assumption 2.7).

* `TBData.intra`: the lattice Fourier series `h̃(p) = ∑_R e^{-ip·(R+τ_α-τ_β)} h_R`.
* `TBData.toRModel`: the data of (2.35), so that `D.toRModel.Hhat b q` is `Ĥ_q`. All hypotheses
  of `RModel` (bounded quasi-periodic Hermitian `h̃`, discreteness of the reciprocal lattices,
  decay and hermiticity of `ĥ`) are proved from `TBData`.
* `TBData.trunc r g`: the truncated data of (2.52)–(2.53): intralayer hopping restricted to
  `‖R‖ < r`, interlayer functions multiplied by `g`.
* `TBData.norm_Hhat_sub_trunc_le`: **second inequality of Lemma 2.3**,
  `‖Ĥ_q - Ĥ_q^τ‖ ≤ C (1 + τ) e^{-(τ-δ) min(γ₁,γ₂)}` for all `q`, with `C = D.Cτ` independent of
  `q`, `τ`, `δ` and of the cutoff function.
* `TBData.errorTau`: **Lemma 2.3**.
-/

namespace DosProofs

open ComplexConjugate Complex Finset

section general

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]

/-- Hopping data with the differences of the intralayer and interlayer functions. -/
def Hopping.sub (M M' : Hopping ι A) : Hopping ι A where
  τ := M.τ
  c := M.c
  intra := fun s α β p ↦ M.intra s α β p - M'.intra s α β p
  inter := fun s α t β ξ ↦ M.inter s α t β ξ - M'.inter s α t β ξ

theorem Hopping.entry_sub (M M' : Hopping ι A) (hτ : M'.τ = M.τ) (hc : M'.c = M.c) (q : ℂ)
    (x y : Label ι A) : (M.sub M').entry q x y = M.entry q x y - M'.entry q x y := by
  unfold Hopping.entry Hopping.sub
  simp only [hτ, hc]
  split_ifs <;> ring

open Classical in
/-- The modulus of an entry (2.35) is bounded by an intralayer and an interlayer term. -/
theorem Hopping.norm_entry_le_gen (N : Hopping ι A) {Di : ℝ} (F : ℂ → ℝ)
    (hintra : ∀ s α β p, ‖N.intra s α β p‖ ≤ Di)
    (hinter : ∀ s α t β ξ, ‖N.c s * N.c t * N.inter s α t β ξ‖ ≤ F ξ) (q : ℂ)
    (x y : Label ι A) :
    ‖N.entry q x y‖ ≤ (if x.lay = y.lay ∧ x.G = y.G then Di else 0)
      + (if x.lay ≠ y.lay ∧ ∀ t, t ≠ x.lay → t ≠ y.lay → y.G t = x.G t then
          F (q + y.G x.lay + ∑ t, x.G t) else 0) := by
  unfold Hopping.entry
  by_cases hl : x.lay = y.lay
  · by_cases hG : x.G = y.G
    · simp only [hl, hG, and_self, ite_true, ne_eq, not_true_eq_false, false_and, ite_false,
        add_zero]
      exact hintra _ _ _ _
    · simp [hl, hG]
  · by_cases h3 : ∀ t, t ≠ x.lay → t ≠ y.lay → y.G t = x.G t
    · simp only [hl, ite_false, false_and, zero_add, ne_eq, not_false_eq_true, true_and]
      simp only [eq_true h3, ite_true]
      have hph : ‖exp (I * (dot (y.G x.lay) (N.τ x.lay x.orb)
          - dot (x.G y.lay) (N.τ y.lay y.orb)))‖ = 1 := by
        have := norm_exp_I_mul (dot (y.G x.lay) (N.τ x.lay x.orb)
          - dot (x.G y.lay) (N.τ y.lay y.orb))
        push_cast at this
        exact this
      calc ‖N.c x.lay * N.c y.lay
              * exp (I * (dot (y.G x.lay) (N.τ x.lay x.orb) - dot (x.G y.lay) (N.τ y.lay y.orb)))
              * N.inter x.lay x.orb y.lay y.orb (q + y.G x.lay + ∑ t, x.G t)‖
          = ‖N.c x.lay * N.c y.lay * N.inter x.lay x.orb y.lay y.orb
              (q + y.G x.lay + ∑ t, x.G t)‖ := by
            rw [show ∀ a b e i : ℂ, a * b * e * i = e * (a * b * i) from fun a b e i ↦ by ring,
              norm_mul, hph, one_mul]
        _ ≤ _ := hinter _ _ _ _ _
    · simp [hl, h3]

variable [Fintype A]

/-- The absolute row sums of a matrix of the form (2.35) on the labels `Ω*` of the lattices
`Λ t`: if the intralayer functions are bounded by `Di`, the interlayer functions by `F`, and the
sums of `F` over the translates of every `Λ t` by `S`, the row sums are at most
`|𝒜| Di + (number of layers) |𝒜| S`. -/
theorem Hopping.row_le_gen (N : Hopping ι A) (Λ : ι → AddSubgroup ℂ) {Di S : ℝ} (F : ℂ → ℝ)
    (hDi : 0 ≤ Di) (hF : ∀ ξ, 0 ≤ F ξ)
    (hintra : ∀ s α β p, ‖N.intra s α β p‖ ≤ Di)
    (hinter : ∀ s α t β ξ, ‖N.c s * N.c t * N.inter s α t β ξ‖ ≤ F ξ)
    (hS : ∀ t p, ∀ s : Finset (Λ t), ∑ g ∈ s, F (p + (g : ℂ)) ≤ S) (q : ℂ)
    (x : {x : Label ι A // (∀ t, x.G t ∈ Λ t) ∧ x.G x.lay = 0})
    (s : Finset {x : Label ι A // (∀ t, x.G t ∈ Λ t) ∧ x.G x.lay = 0}) :
    ∑ y ∈ s, ‖N.entry q x.1 y.1‖
      ≤ Fintype.card A * Di + Fintype.card ι * (Fintype.card A * S) := by
  classical
  set f₁ : {x : Label ι A // (∀ t, x.G t ∈ Λ t) ∧ x.G x.lay = 0} → ℝ := fun y ↦ if x.1.lay = y.1.lay ∧ x.1.G = y.1.G then Di else 0 with hf₁
  set f₂ : {x : Label ι A // (∀ t, x.G t ∈ Λ t) ∧ x.G x.lay = 0} → ℝ := fun y ↦
    if x.1.lay ≠ y.1.lay ∧ ∀ t, t ≠ x.1.lay → t ≠ y.1.lay → y.1.G t = x.1.G t then
      F (q + y.1.G x.1.lay + ∑ t, x.1.G t) else 0 with hf₂
  have h1 : ∑ y ∈ s, f₁ y ≤ Fintype.card A * Di := by
    refine sum_le_of_code f₁ (fun y ↦ y.1.orb) (fun _ ↦ Di) (fun u ↦ ?_) (fun y hy ↦ ?_)
      (fun y y' hy hy' he ↦ ?_) s
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ u) hDi
    · simp only [hf₁]; split_ifs <;> simp [hDi]
    · have hy1 : x.1.lay = y.1.lay ∧ x.1.G = y.1.G := by
        by_contra h; exact hy (by simp only [hf₁, eq_false h, ite_false])
      have hy2 : x.1.lay = y'.1.lay ∧ x.1.G = y'.1.G := by
        by_contra h; exact hy' (by simp only [hf₁, eq_false h, ite_false])
      exact Subtype.ext (Label.ext' (hy1.1.symm.trans hy2.1) (hy1.2.symm.trans hy2.2) he)
  have h2 : ∑ y ∈ s, f₂ y ≤ Fintype.card ι * (Fintype.card A * S) := by
    refine sum_le_of_code f₂
      (fun y ↦ (y.1.lay, y.1.orb, (⟨y.1.G x.1.lay, y.2.1 _⟩ : Λ x.1.lay)))
      (fun z ↦ F ((q + ∑ t, x.1.G t) + (z.2.2 : ℂ)))
      (fun u ↦ ?_) (fun y hy ↦ ?_) (fun y y' hy hy' he ↦ ?_) s
    · set img : Finset (Λ x.1.lay) := u.image fun z ↦ z.2.2 with himg
      have hsub : u ⊆ (univ : Finset ι) ×ˢ ((univ : Finset A) ×ˢ img) := by
        intro z hz
        simp only [mem_product, mem_univ, true_and, himg, mem_image]
        exact ⟨z, hz, rfl⟩
      refine (sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ hF _).trans ?_
      rw [sum_product]
      have hin : ∀ t : ι, ∑ z ∈ (univ : Finset A) ×ˢ img,
          F ((q + ∑ t, x.1.G t) + (z.2 : ℂ)) ≤ Fintype.card A * S := by
        intro t
        rw [sum_product]
        calc _ ≤ ∑ _β : A, S := sum_le_sum fun β _ ↦ hS _ _ _
          _ = Fintype.card A * S := by rw [sum_const, nsmul_eq_mul, card_univ]
      calc _ ≤ ∑ _t : ι, (Fintype.card A * S : ℝ) := sum_le_sum fun t _ ↦ hin t
        _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]
    · simp only [hf₂]
      split_ifs with h
      · rw [show q + y.1.G x.1.lay + ∑ t, x.1.G t = q + ∑ t, x.1.G t + y.1.G x.1.lay by ring]
      · exact hF _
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
  calc ∑ y ∈ s, ‖N.entry q x.1 y.1‖ ≤ ∑ y ∈ s, (f₁ y + f₂ y) :=
        sum_le_sum fun y _ ↦ N.norm_entry_le_gen F hintra hinter q x.1 y.1
    _ = ∑ y ∈ s, f₁ y + ∑ y ∈ s, f₂ y := sum_add_distrib
    _ ≤ _ := add_le_add h1 h2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- **Difference of two operators with matrices of the form (2.35).** If `T` and `T'` have the
matrices of the hopping data `M` and `M'` (same `τ` and `c`, both Hermitian) on the labels of
the lattices `Λ t`, then `‖T - T'‖` is bounded by the absolute row sums of the difference. -/
theorem norm_sub_le_of_entries (M M' : Hopping ι A) (hτ : M'.τ = M.τ) (hc : M'.c = M.c)
    (Λ : ι → AddSubgroup ℂ) {Di S : ℝ} (F : ℂ → ℝ) (hDi : 0 ≤ Di) (hS0 : 0 ≤ S) (hF : ∀ ξ, 0 ≤ F ξ)
    (hintra : ∀ s α β p, ‖M.intra s α β p - M'.intra s α β p‖ ≤ Di)
    (hinter : ∀ s α t β ξ, ‖M.c s * M.c t * (M.inter s α t β ξ - M'.inter s α t β ξ)‖ ≤ F ξ)
    (hS : ∀ t p, ∀ s : Finset (Λ t), ∑ g ∈ s, F (p + (g : ℂ)) ≤ S) (q : ℂ)
    (b : HilbertBasis {x : Label ι A // (∀ t, x.G t ∈ Λ t) ∧ x.G x.lay = 0} ℂ H)
    (T T' : H →L[ℂ] H)
    (hT : ∀ x y, inner ℂ (b x) (T (b y)) = M.entry q x.1 y.1)
    (hT' : ∀ x y, inner ℂ (b x) (T' (b y)) = M'.entry q x.1 y.1)
    (hh : ∀ x y : {x : Label ι A // (∀ t, x.G t ∈ Λ t) ∧ x.G x.lay = 0},
      M.entry q y.1 x.1 = conj (M.entry q x.1 y.1))
    (hh' : ∀ x y : {x : Label ι A // (∀ t, x.G t ∈ Λ t) ∧ x.G x.lay = 0},
      M'.entry q y.1 x.1 = conj (M'.entry q x.1 y.1)) :
    ‖T - T'‖ ≤ Fintype.card A * Di + Fintype.card ι * (Fintype.card A * S) := by
  have hC : 0 ≤ Fintype.card A * Di + Fintype.card ι * (Fintype.card A * S) := by positivity
  have hrow := (M.sub M').row_le_gen Λ F hDi hF hintra hinter hS q
  have hherm : ∀ x y : {x : Label ι A // (∀ t, x.G t ∈ Λ t) ∧ x.G x.lay = 0},
      (M.sub M').entry q y.1 x.1 = conj ((M.sub M').entry q x.1 y.1) := by
    intro x y
    rw [M.entry_sub M' hτ hc, M.entry_sub M' hτ hc, map_sub, hh, hh']
  have hSch : SchurBound (fun x y : {x : Label ι A // (∀ t, x.G t ∈ Λ t) ∧ x.G x.lay = 0} ↦
      (M.sub M').entry q x.1 y.1) (Fintype.card A * Di + Fintype.card ι * (Fintype.card A * S)) := by
    refine ⟨fun x s ↦ hrow x s, fun y s ↦ ?_⟩
    refine le_trans (le_of_eq (sum_congr rfl fun x _ ↦ ?_)) (hrow y s)
    rw [hherm x y, RCLike.norm_conj]
  have heq : T - T' = opOfEntries b fun x y ↦ (M.sub M').entry q x.1 y.1 := by
    refine eq_opOfEntries b fun x y ↦ ?_
    rw [sub_apply, inner_sub_right, hT, hT', M.entry_sub M' hτ hc]
  rw [heq]
  exact norm_opOfEntries_le b hC hSch

end general

/-! ### Lattices -/

theorem pt_zero (a b : ℂ) : pt a b 0 = 0 := by simp [pt]

theorem pt_add (a b : ℂ) (m n : ℤ × ℤ) : pt a b (m + n) = pt a b m + pt a b n := by
  simp only [pt, Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem pt_neg (a b : ℂ) (n : ℤ × ℤ) : pt a b (-n) = -pt a b n := by
  simp only [pt, Prod.fst_neg, Prod.snd_neg]; push_cast; ring

theorem pt_sub (a b : ℂ) (m n : ℤ × ℤ) : pt a b (m - n) = pt a b m - pt a b n := by
  simp only [pt, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

/-- The lattice points as an additive homomorphism. -/
noncomputable def ptHom (a b : ℂ) : ℤ × ℤ →+ ℂ where
  toFun := pt a b
  map_zero' := pt_zero a b
  map_add' := pt_add a b

theorem dot_pt_left (a b v : ℂ) (p : ℤ × ℤ) :
    dot (pt a b p) v = p.1 * dot a v + p.2 * dot b v := by
  simp only [dot, pt, add_re, add_im, mul_re, mul_im, intCast_re, intCast_im]
  ring

/-- A lower bound of the length of the nonzero vectors of the lattice spanned by `a`, `b`. -/
noncomputable def sepConst (a b : ℂ) : ℝ := |(conj a * b).im| / (2 * (‖a‖ + ‖b‖))

theorem sepConst_pos {a b : ℂ} (h : (conj a * b).im ≠ 0) : 0 < sepConst a b := by
  have h1 : 0 < ‖a‖ := norm_pos_of_im_ne_zero h
  have h2 : 0 < |(conj a * b).im| := abs_pos.mpr h
  unfold sepConst
  positivity

theorem sepConst_le_norm_pt {a b : ℂ} (h : (conj a * b).im ≠ 0) {n : ℤ × ℤ} (hn : n ≠ 0) :
    sepConst a b ≤ ‖pt a b n‖ := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨h1, h2⟩ := abs_coord_le h n hlt
  have h0 : 0 < ‖a‖ := norm_pos_of_im_ne_zero h
  have hc : 0 < |(conj a * b).im| := abs_pos.mpr h
  have hval : sepConst a b * (‖a‖ + ‖b‖) / |(conj a * b).im| = 1 / 2 := by
    unfold sepConst
    field_simp
  rw [hval] at h1 h2
  have hz : ∀ k : ℤ, |(k : ℝ)| ≤ 1 / 2 → k = 0 := by
    intro k hk
    have h3 : |k| < 1 := by
      have : ((|k| : ℤ) : ℝ) < 1 := by rw [Int.cast_abs]; linarith
      exact_mod_cast this
    exact Int.abs_lt_one_iff.mp h3
  exact hn (Prod.ext (hz _ h1) (hz _ h2))

theorem sepConst_le_norm_sub {a b : ℂ} (h : (conj a * b).im ≠ 0) {m n : ℤ × ℤ} (hmn : m ≠ n) :
    sepConst a b ≤ ‖pt a b m - pt a b n‖ := by
  rw [← pt_sub]
  exact sepConst_le_norm_pt h (sub_ne_zero.mpr hmn)

theorem norm_exp_neg_I_mul (t : ℝ) : ‖exp (-(I * (t : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-- A sum of terms `e_n h_n` with `|e_n| = 1` and `|h_n| ≤ C w_n`, where the finite sums of the
weights `w_n ≥ 0` are at most `S`. -/
theorem norm_tsum_phase_le {X : Type*} (e h : X → ℂ) (w : X → ℝ) {C S : ℝ} (he : ∀ n, ‖e n‖ = 1)
    (hC : 0 ≤ C) (hw0 : ∀ n, 0 ≤ w n) (hw : ∀ s : Finset X, ∑ n ∈ s, w n ≤ S)
    (hh : ∀ n, ‖h n‖ ≤ C * w n) :
    Summable (fun n ↦ e n * h n) ∧ ‖∑' n, e n * h n‖ ≤ C * S := by
  have hsw : Summable w := summable_of_sum_le hw0 hw
  have hn : ∀ n, ‖e n * h n‖ ≤ C * w n := fun n ↦ by rw [norm_mul, he, one_mul]; exact hh n
  have hsn : Summable fun n ↦ ‖e n * h n‖ :=
    Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) hn (hsw.mul_left C)
  refine ⟨hsn.of_norm, (norm_tsum_le_tsum_norm hsn).trans ?_⟩
  calc ∑' n, ‖e n * h n‖ ≤ ∑' n, C * w n := hsn.tsum_le_tsum hn (hsw.mul_left C)
    _ = C * ∑' n, w n := tsum_mul_left
    _ ≤ C * S := mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le hw0 hw) hC

/-- The constant `8 e^{γδ/2}/(γδ)²` of `discrete_sum_finset`. -/
noncomputable def sumK (γ δ : ℝ) : ℝ := 8 * Real.exp (γ * δ / 2) / (γ * δ) ^ 2

/-- The constant `8 e^{γδ} δ⁻² (1/γ + 1/γ²)` of `discrete_tail_finset`. -/
noncomputable def tailK (γ δ : ℝ) : ℝ := 8 * Real.exp (γ * δ) / δ ^ 2 * (1 / γ + 1 / γ ^ 2)

theorem sumK_nonneg (γ δ : ℝ) : 0 ≤ sumK γ δ := by unfold sumK; positivity

theorem tailK_nonneg {γ : ℝ} (hγ : 0 < γ) (δ : ℝ) : 0 ≤ tailK γ δ := by unfold tailK; positivity

/-! ### The tight-binding data -/

/-- The tight-binding data of Section 2 (lattices, orbital shifts, hopping coefficients and
transforms, Assumptions 2.4 and 2.7). -/
structure TBData (ι A : Type*) where
  /-- first basis vector of the lattice `ℛ_t` -/
  a₁ : ι → ℂ
  /-- second basis vector of the lattice `ℛ_t` -/
  a₂ : ι → ℂ
  /-- first basis vector of the reciprocal lattice `ℛ_t^*` -/
  b₁ : ι → ℂ
  /-- second basis vector of the reciprocal lattice `ℛ_t^*` -/
  b₂ : ι → ℂ
  dual₁₁ : ∀ t, dot (b₁ t) (a₁ t) = 2 * Real.pi
  dual₁₂ : ∀ t, dot (b₁ t) (a₂ t) = 0
  dual₂₁ : ∀ t, dot (b₂ t) (a₁ t) = 0
  dual₂₂ : ∀ t, dot (b₂ t) (a₂ t) = 2 * Real.pi
  /-- the orbital shifts `τ_{tα}` -/
  τ : ι → A → ℂ
  /-- the intralayer hopping coefficients `(h_{tβ}^{tα})_R`, `R = n₁ a₁ + n₂ a₂` -/
  hin : ι → A → A → ℤ × ℤ → ℂ
  /-- the Fourier transforms `ĥ_{tβ}^{sα}` of the interlayer hopping functions -/
  hhat : ι → A → ι → A → ℂ → ℂ
  /-- decay rate of the intralayer hopping -/
  γ₁ : ℝ
  /-- decay rate of the transforms of the interlayer hopping -/
  γ₂ : ℝ
  Cin : ℝ
  Cout : ℝ
  γ₁_pos : 0 < γ₁
  γ₂_pos : 0 < γ₂
  Cin_nonneg : 0 ≤ Cin
  Cout_nonneg : 0 ≤ Cout
  hin_le : ∀ t α β n, ‖hin t α β n‖ ≤ Cin * Real.exp (-(γ₁ * ‖pt (a₁ t) (a₂ t) n‖))
  hhat_le : ∀ s α t β ξ, ‖hhat s α t β ξ‖ ≤ Cout * Real.exp (-(γ₂ * ‖ξ‖))
  hin_herm : ∀ t α β n, hin t β α n = conj (hin t α β (-n))
  hhat_herm : ∀ s α t β ξ, hhat t β s α ξ = conj (hhat s α t β ξ)

namespace TBData

variable {ι A : Type*}

theorem det_mul (D : TBData ι A) (t : ι) :
    (conj (D.a₁ t) * D.a₂ t).im * (conj (D.b₁ t) * D.b₂ t).im = 4 * Real.pi ^ 2 := by
  have key : (conj (D.a₁ t) * D.a₂ t).im * (conj (D.b₁ t) * D.b₂ t).im
      = dot (D.b₁ t) (D.a₁ t) * dot (D.b₂ t) (D.a₂ t)
        - dot (D.b₁ t) (D.a₂ t) * dot (D.b₂ t) (D.a₁ t) := by
    simp only [dot, mul_im, conj_re, conj_im]; ring
  rw [key, D.dual₁₁, D.dual₁₂, D.dual₂₁, D.dual₂₂]; ring

theorem hA (D : TBData ι A) (t : ι) : (conj (D.a₁ t) * D.a₂ t).im ≠ 0 := by
  intro h
  have := D.det_mul t
  rw [h, zero_mul] at this
  nlinarith [Real.pi_pos]

theorem hB (D : TBData ι A) (t : ι) : (conj (D.b₁ t) * D.b₂ t).im ≠ 0 := by
  intro h
  have := D.det_mul t
  rw [h, mul_zero] at this
  nlinarith [Real.pi_pos]

/-- `e^{iG·R} = 1` for `G ∈ ℛ_t^*` and `R ∈ ℛ_t`. -/
theorem exp_dot_lattice (D : TBData ι A) (t : ι) (m n : ℤ × ℤ) :
    exp (I * dot (pt (D.b₁ t) (D.b₂ t) m) (pt (D.a₁ t) (D.a₂ t) n)) = 1 := by
  rw [exp_I_mul_eq_one_iff]
  refine ⟨m.1 * n.1 + m.2 * n.2, ?_⟩
  rw [dot_pt, dot_pt_left, dot_pt_left, D.dual₁₁, D.dual₁₂, D.dual₂₁, D.dual₂₂]
  push_cast
  ring

/-- The lattice Fourier series `h̃_{tβ}^{tα}(p) = ∑_R e^{-ip·(R+τ_{tα}-τ_{tβ})} (h_{tβ}^{tα})_R`. -/
noncomputable def intra (D : TBData ι A) (t : ι) (α β : A) (p : ℂ) : ℂ :=
  ∑' n : ℤ × ℤ, exp (-(I * dot p (pt (D.a₁ t) (D.a₂ t) n + (D.τ t α - D.τ t β)))) * D.hin t α β n

theorem lattice_sum_le (D : TBData ι A) (t : ι) (s : Finset (ℤ × ℤ)) :
    ∑ n ∈ s, Real.exp (-(D.γ₁ * ‖pt (D.a₁ t) (D.a₂ t) n‖))
      ≤ sumK D.γ₁ (sepConst (D.a₁ t) (D.a₂ t)) :=
  discrete_sum_finset _ (sepConst_pos (D.hA t)) (fun _ _ h ↦ sepConst_le_norm_sub (D.hA t) h)
    D.γ₁_pos s

theorem lattice_tail_le (D : TBData ι A) (t : ι) {r : ℝ} (hr : 0 ≤ r) (s : Finset (ℤ × ℤ)) :
    ∑ n ∈ s, (if r ≤ ‖pt (D.a₁ t) (D.a₂ t) n‖ then
        Real.exp (-(D.γ₁ * ‖pt (D.a₁ t) (D.a₂ t) n‖)) else 0)
      ≤ tailK D.γ₁ (sepConst (D.a₁ t) (D.a₂ t)) * ((1 + r) * Real.exp (-(D.γ₁ * r))) := by
  rw [← Finset.sum_filter]
  exact discrete_tail_finset _ (sepConst_pos (D.hA t))
    (fun _ _ h ↦ sepConst_le_norm_sub (D.hA t) h) D.γ₁_pos hr _
    fun i hi ↦ (Finset.mem_filter.mp hi).2

theorem intra_summable (D : TBData ι A) (t : ι) (α β : A) (p : ℂ) :
    Summable fun n : ℤ × ℤ ↦
      exp (-(I * dot p (pt (D.a₁ t) (D.a₂ t) n + (D.τ t α - D.τ t β)))) * D.hin t α β n :=
  (norm_tsum_phase_le _ _ _ (fun _ ↦ norm_exp_neg_I_mul _) D.Cin_nonneg
    (fun _ ↦ (Real.exp_pos _).le) (D.lattice_sum_le t) (D.hin_le t α β)).1

theorem norm_intra_le (D : TBData ι A) (t : ι) (α β : A) (p : ℂ) :
    ‖D.intra t α β p‖ ≤ D.Cin * sumK D.γ₁ (sepConst (D.a₁ t) (D.a₂ t)) :=
  (norm_tsum_phase_le _ _ _ (fun _ ↦ norm_exp_neg_I_mul _) D.Cin_nonneg
    (fun _ ↦ (Real.exp_pos _).le) (D.lattice_sum_le t) (D.hin_le t α β)).2

theorem intra_herm (D : TBData ι A) (t : ι) (α β : A) (p : ℂ) :
    D.intra t β α p = conj (D.intra t α β p) := by
  unfold intra
  rw [conj_tsum, ← (Equiv.neg (ℤ × ℤ)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [map_mul, ← exp_conj, Equiv.neg_apply, D.hin_herm t α β (-n), neg_neg, pt_neg]
  congr 2
  simp only [map_neg, map_mul, conj_I, conj_ofReal]
  rw [show -pt (D.a₁ t) (D.a₂ t) n + (D.τ t β - D.τ t α)
    = -(pt (D.a₁ t) (D.a₂ t) n + (D.τ t α - D.τ t β)) by ring]
  have : dot p (-(pt (D.a₁ t) (D.a₂ t) n + (D.τ t α - D.τ t β)))
      = -dot p (pt (D.a₁ t) (D.a₂ t) n + (D.τ t α - D.τ t β)) := by
    simp only [dot, neg_re, neg_im]; ring
  rw [this]
  push_cast
  ring

theorem intra_qp (D : TBData ι A) (t : ι) (α β : A) (p : ℂ) (m : ℤ × ℤ) :
    D.intra t α β (p - pt (D.b₁ t) (D.b₂ t) m)
      = exp (I * dot (pt (D.b₁ t) (D.b₂ t) m) (D.τ t α - D.τ t β)) * D.intra t α β p :=
  intra_quasiperiodic (fun n ↦ pt (D.a₁ t) (D.a₂ t) n) (D.hin t α β) (D.τ t α - D.τ t β) _
    (fun n ↦ D.exp_dot_lattice t m n) p

variable [Fintype ι]

/-- A common lower bound of the lengths of the nonzero reciprocal lattice vectors. -/
noncomputable def δr (D : TBData ι A) : ℝ := (∑ t, (sepConst (D.b₁ t) (D.b₂ t))⁻¹ + 1)⁻¹

theorem δr_pos (D : TBData ι A) : 0 < D.δr := by
  unfold δr
  have : 0 ≤ ∑ t, (sepConst (D.b₁ t) (D.b₂ t))⁻¹ :=
    Finset.sum_nonneg fun t _ ↦ (inv_pos.mpr (sepConst_pos (D.hB t))).le
  positivity

theorem δr_le (D : TBData ι A) (t : ι) : D.δr ≤ sepConst (D.b₁ t) (D.b₂ t) := by
  unfold δr
  have hpos := sepConst_pos (D.hB t)
  have h1 : (sepConst (D.b₁ t) (D.b₂ t))⁻¹ ≤ ∑ t, (sepConst (D.b₁ t) (D.b₂ t))⁻¹ :=
    Finset.single_le_sum (f := fun t ↦ (sepConst (D.b₁ t) (D.b₂ t))⁻¹)
      (fun t _ ↦ (inv_pos.mpr (sepConst_pos (D.hB t))).le) (Finset.mem_univ t)
  rw [inv_le_comm₀ (by linarith [inv_pos.mpr hpos]) hpos]
  linarith

/-- The constants `c_t^* = |Γ_t^*|^{1/2}`. -/
noncomputable def cst (D : TBData ι A) (t : ι) : ℝ := √|(conj (D.b₁ t) * D.b₂ t).im|

/-- The sum of the constants `c_t^*`. -/
noncomputable def cs (D : TBData ι A) : ℝ := ∑ t, D.cst t

omit [Fintype ι] in
theorem cst_nonneg (D : TBData ι A) (t : ι) : 0 ≤ D.cst t := Real.sqrt_nonneg _

theorem cst_le (D : TBData ι A) (t : ι) : D.cst t ≤ D.cs :=
  Finset.single_le_sum (f := fun t ↦ D.cst t) (fun t _ ↦ D.cst_nonneg t) (Finset.mem_univ t)

theorem cs_nonneg (D : TBData ι A) : 0 ≤ D.cs := Finset.sum_nonneg fun t _ ↦ D.cst_nonneg t

/-- A common bound of the intralayer functions `h̃`. -/
noncomputable def Ci (D : TBData ι A) : ℝ := ∑ t, D.Cin * sumK D.γ₁ (sepConst (D.a₁ t) (D.a₂ t))

theorem norm_c_mul_le (D : TBData ι A) (s t : ι) (z : ℂ) :
    ‖(D.cst s : ℂ) * (D.cst t : ℂ) * z‖ ≤ D.cs ^ 2 * ‖z‖ := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (D.cst_nonneg s),
    Real.norm_of_nonneg (D.cst_nonneg t), pow_two]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (D.cst_le s) (D.cst_le t) (D.cst_nonneg t) D.cs_nonneg) (norm_nonneg z)

/-- **The data of the reciprocal Hamiltonian (2.35) built from the tight-binding data.** -/
noncomputable def toRModel (D : TBData ι A) : RModel ι A where
  τ := D.τ
  c := fun t ↦ (D.cst t : ℂ)
  intra := D.intra
  inter := D.hhat
  Λ := fun t ↦ (ptHom (D.b₁ t) (D.b₂ t)).range
  δ := D.δr
  δ_pos := D.δr_pos
  sep := by
    rintro t g ⟨m, rfl⟩ hg
    refine (D.δr_le t).trans (sepConst_le_norm_pt (D.hB t) fun hm ↦ hg ?_)
    rw [hm]; exact pt_zero _ _
  γ := D.γ₂
  γ_pos := D.γ₂_pos
  Ci := D.Ci
  Ce := D.cs ^ 2 * D.Cout
  Ci_nonneg := Finset.sum_nonneg fun t _ ↦ mul_nonneg D.Cin_nonneg (sumK_nonneg _ _)
  Ce_nonneg := mul_nonneg (pow_two_nonneg _) D.Cout_nonneg
  c_real := fun s ↦ conj_ofReal _
  intra_le := fun s α β p ↦ (D.norm_intra_le s α β p).trans
    (Finset.single_le_sum (f := fun t ↦ D.Cin * sumK D.γ₁ (sepConst (D.a₁ t) (D.a₂ t)))
      (fun t _ ↦ mul_nonneg D.Cin_nonneg (sumK_nonneg _ _)) (Finset.mem_univ s))
  inter_le := fun s α t β ξ ↦ (D.norm_c_mul_le s t _).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (D.hhat_le s α t β ξ) (pow_two_nonneg _))
  intra_herm := D.intra_herm
  inter_herm := D.hhat_herm
  intra_qp := by
    rintro s α β p g ⟨m, rfl⟩
    exact D.intra_qp s α β p m

/-- **The truncated data of (2.52)–(2.53)**: intralayer hopping restricted to `‖R‖ < r`, and
the interlayer functions multiplied by a cutoff function `g` with values in `[0, 1]`. -/
noncomputable def trunc (D : TBData ι A) (r : ℝ) (g : ℂ → ℝ) (hg : ∀ ξ, 0 ≤ g ξ ∧ g ξ ≤ 1) :
    TBData ι A :=
  { D with
    hin := fun t α β n ↦ if ‖pt (D.a₁ t) (D.a₂ t) n‖ < r then D.hin t α β n else 0
    hhat := fun s α t β ξ ↦ (g ξ : ℂ) * D.hhat s α t β ξ
    hin_le := fun t α β n ↦ by
      split_ifs
      · exact D.hin_le t α β n
      · rw [norm_zero]; exact mul_nonneg D.Cin_nonneg (Real.exp_pos _).le
    hhat_le := fun s α t β ξ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg ξ).1]
      calc g ξ * ‖D.hhat s α t β ξ‖ ≤ 1 * ‖D.hhat s α t β ξ‖ :=
            mul_le_mul_of_nonneg_right (hg ξ).2 (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact D.hhat_le s α t β ξ
    hin_herm := fun t α β n ↦ by
      rw [pt_neg, norm_neg]
      split_ifs
      · exact D.hin_herm t α β n
      · rw [map_zero]
    hhat_herm := fun s α t β ξ ↦ by
      rw [map_mul, conj_ofReal, D.hhat_herm s α t β ξ] }

omit [Fintype ι] in
theorem trunc_intra (D : TBData ι A) (r : ℝ) (g : ℂ → ℝ) (hg : ∀ ξ, 0 ≤ g ξ ∧ g ξ ≤ 1) (t : ι)
    (α β : A) (p : ℂ) :
    (D.trunc r g hg).intra t α β p
      = ∑' n : ℤ × ℤ, exp (-(I * dot p (pt (D.a₁ t) (D.a₂ t) n + (D.τ t α - D.τ t β))))
          * (if ‖pt (D.a₁ t) (D.a₂ t) n‖ < r then D.hin t α β n else 0) := rfl

omit [Fintype ι] in
/-- The intralayer part of the truncation error: the tail of the lattice Fourier series. -/
theorem intra_sub_trunc_le (D : TBData ι A) {r : ℝ} (hr : 0 ≤ r) (g : ℂ → ℝ)
    (hg : ∀ ξ, 0 ≤ g ξ ∧ g ξ ≤ 1) (t : ι) (α β : A) (p : ℂ) :
    ‖D.intra t α β p - (D.trunc r g hg).intra t α β p‖
      ≤ D.Cin * (tailK D.γ₁ (sepConst (D.a₁ t) (D.a₂ t)) * ((1 + r) * Real.exp (-(D.γ₁ * r)))) := by
  have hs1 := D.intra_summable t α β p
  have hs2 : Summable fun n : ℤ × ℤ ↦
      exp (-(I * dot p (pt (D.a₁ t) (D.a₂ t) n + (D.τ t α - D.τ t β))))
        * (if ‖pt (D.a₁ t) (D.a₂ t) n‖ < r then D.hin t α β n else 0) :=
    (D.trunc r g hg).intra_summable t α β p
  rw [trunc_intra, intra, ← hs1.tsum_sub hs2]
  have hcongr : ∀ n : ℤ × ℤ,
      exp (-(I * dot p (pt (D.a₁ t) (D.a₂ t) n + (D.τ t α - D.τ t β)))) * D.hin t α β n
        - exp (-(I * dot p (pt (D.a₁ t) (D.a₂ t) n + (D.τ t α - D.τ t β))))
          * (if ‖pt (D.a₁ t) (D.a₂ t) n‖ < r then D.hin t α β n else 0)
      = exp (-(I * dot p (pt (D.a₁ t) (D.a₂ t) n + (D.τ t α - D.τ t β))))
          * (if r ≤ ‖pt (D.a₁ t) (D.a₂ t) n‖ then D.hin t α β n else 0) := by
    intro n
    by_cases h : ‖pt (D.a₁ t) (D.a₂ t) n‖ < r
    · simp only [eq_true h, ite_true, eq_false (not_le.mpr h), ite_false, sub_self, mul_zero]
    · simp only [eq_false h, ite_false, eq_true (not_lt.mp h), ite_true, mul_zero, sub_zero]
  rw [tsum_congr hcongr]
  refine (norm_tsum_phase_le _ _
    (fun n ↦ if r ≤ ‖pt (D.a₁ t) (D.a₂ t) n‖ then
      Real.exp (-(D.γ₁ * ‖pt (D.a₁ t) (D.a₂ t) n‖)) else 0)
    (fun _ ↦ norm_exp_neg_I_mul _) D.Cin_nonneg (fun n ↦ ?_) (D.lattice_tail_le t hr)
    (fun n ↦ ?_)).2
  · split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  · split_ifs
    · exact D.hin_le t α β n
    · simp

variable [DecidableEq ι] [Fintype A]

/-- The constant of **Lemma 2.3**. It depends only on the lattices, on the number of orbitals
and layers, and on the constants and rates of Assumption 2.4. -/
noncomputable def Cτ (D : TBData ι A) : ℝ :=
  Fintype.card A * (∑ t, D.Cin * tailK D.γ₁ (sepConst (D.a₁ t) (D.a₂ t)))
    + Fintype.card ι * (Fintype.card A * (D.cs ^ 2 * D.Cout * tailK D.γ₂ D.δr))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- **Lemma 2.3, second inequality.** For the cutoff radius `r = τ`, a width `0 ≤ δ ≤ τ` and
any cutoff function `g` with values in `[0, 1]` and `g = 1` on `‖ξ‖ ≤ τ - δ`,
`‖Ĥ_q - Ĥ_q^τ‖ ≤ C (1 + τ) e^{-(τ-δ) min(γ₁,γ₂)}` for all `q`, with `C = D.Cτ`. -/
theorem norm_Hhat_sub_trunc_le (D : TBData ι A) {r δg : ℝ} (hδ : 0 ≤ δg) (hr : δg ≤ r)
    (g : ℂ → ℝ) (hg : ∀ ξ, 0 ≤ g ξ ∧ g ξ ≤ 1) (hg1 : ∀ ξ, ‖ξ‖ ≤ r - δg → g ξ = 1)
    (b : HilbertBasis D.toRModel.Lab ℂ H) (q : ℂ) :
    ‖D.toRModel.Hhat b q - (D.trunc r g hg).toRModel.Hhat b q‖
      ≤ D.Cτ * ((1 + r) * Real.exp (-((r - δg) * min D.γ₁ D.γ₂))) := by
  have hr0 : 0 ≤ r := hδ.trans hr
  have hrd : 0 ≤ r - δg := sub_nonneg.mpr hr
  set S₁ : ℝ := ∑ t, D.Cin * tailK D.γ₁ (sepConst (D.a₁ t) (D.a₂ t)) with hS₁
  have hS₁0 : 0 ≤ S₁ := Finset.sum_nonneg fun t _ ↦
    mul_nonneg D.Cin_nonneg (tailK_nonneg D.γ₁_pos _)
  set Ce : ℝ := D.cs ^ 2 * D.Cout with hCe
  have hCe0 : 0 ≤ Ce := mul_nonneg (pow_two_nonneg _) D.Cout_nonneg
  have hK2 : 0 ≤ tailK D.γ₂ D.δr := tailK_nonneg D.γ₂_pos _
  set F : ℂ → ℝ := fun ξ ↦ if r - δg ≤ ‖ξ‖ then Ce * Real.exp (-(D.γ₂ * ‖ξ‖)) else 0 with hF
  have hF0 : ∀ ξ, 0 ≤ F ξ := fun ξ ↦ by
    simp only [hF]; split_ifs
    · exact mul_nonneg hCe0 (Real.exp_pos _).le
    · exact le_rfl
  have hintra : ∀ s α β p, ‖D.toRModel.intra s α β p - (D.trunc r g hg).toRModel.intra s α β p‖
      ≤ S₁ * ((1 + r) * Real.exp (-(D.γ₁ * r))) := by
    intro s α β p
    refine (D.intra_sub_trunc_le hr0 g hg s α β p).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact Finset.single_le_sum (f := fun t ↦ D.Cin * tailK D.γ₁ (sepConst (D.a₁ t) (D.a₂ t)))
      (fun t _ ↦ mul_nonneg D.Cin_nonneg (tailK_nonneg D.γ₁_pos _)) (Finset.mem_univ s)
  have hinter : ∀ s α t β ξ, ‖D.toRModel.c s * D.toRModel.c t
      * (D.toRModel.inter s α t β ξ - (D.trunc r g hg).toRModel.inter s α t β ξ)‖ ≤ F ξ := by
    intro s α t β ξ
    show ‖(D.cst s : ℂ) * (D.cst t : ℂ) * (D.hhat s α t β ξ - (g ξ : ℂ) * D.hhat s α t β ξ)‖ ≤ F ξ
    by_cases hξ : r - δg ≤ ‖ξ‖
    · simp only [hF, eq_true hξ, ite_true]
      refine (D.norm_c_mul_le s t _).trans ?_
      rw [hCe, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (pow_two_nonneg _)
      have h1 : D.hhat s α t β ξ - (g ξ : ℂ) * D.hhat s α t β ξ
          = ((1 - g ξ : ℝ) : ℂ) * D.hhat s α t β ξ := by push_cast; ring
      rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hg ξ).2])]
      calc (1 - g ξ) * ‖D.hhat s α t β ξ‖ ≤ 1 * ‖D.hhat s α t β ξ‖ :=
            mul_le_mul_of_nonneg_right (by linarith [(hg ξ).1]) (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact D.hhat_le s α t β ξ
    · rw [hg1 ξ (not_le.mp hξ).le]
      simp only [hF, eq_false hξ, ite_false, ofReal_one, one_mul, sub_self, mul_zero, norm_zero,
        le_refl]
  have hS : ∀ t p, ∀ s : Finset (D.toRModel.Λ t), ∑ G ∈ s, F (p + (G : ℂ))
      ≤ Ce * (tailK D.γ₂ D.δr * ((1 + (r - δg)) * Real.exp (-(D.γ₂ * (r - δg))))) := by
    intro t p s
    have h1 : ∀ G : D.toRModel.Λ t, F (p + (G : ℂ))
        = Ce * (if r - δg ≤ ‖p + (G : ℂ)‖ then Real.exp (-(D.γ₂ * ‖p + (G : ℂ)‖)) else 0) := by
      intro G; simp only [hF]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun G _ ↦ h1 G, ← Finset.mul_sum, ← Finset.sum_filter]
    refine mul_le_mul_of_nonneg_left ?_ hCe0
    refine discrete_tail_finset (fun G : D.toRModel.Λ t ↦ p + (G : ℂ)) D.δr_pos
      (fun G G' hne ↦ ?_) D.γ₂_pos hrd _ fun i hi ↦ (Finset.mem_filter.mp hi).2
    have h2 : p + (G : ℂ) - (p + (G' : ℂ)) = ((G - G' : D.toRModel.Λ t) : ℂ) := by
      push_cast; ring
    rw [h2]
    exact D.toRModel.sep t _ (G - G').2 fun h ↦ hne (sub_eq_zero.mp (Subtype.ext h))
  have key := norm_sub_le_of_entries D.toRModel.toHopping (D.trunc r g hg).toRModel.toHopping
    rfl rfl D.toRModel.Λ F (mul_nonneg hS₁0 (by positivity))
    (mul_nonneg hCe0 (mul_nonneg hK2 (by positivity))) hF0 hintra hinter hS q b
    (D.toRModel.Hhat b q) ((D.trunc r g hg).toRModel.Hhat b q)
    (D.toRModel.Hhat_entry b q) ((D.trunc r g hg).toRModel.Hhat_entry b q)
    (D.toRModel.entry_herm q) ((D.trunc r g hg).toRModel.entry_herm q)
  refine key.trans ?_
  set m : ℝ := min D.γ₁ D.γ₂ with hm
  have hm1 : m ≤ D.γ₁ := min_le_left _ _
  have hm2 : m ≤ D.γ₂ := min_le_right _ _
  have hE1 : Real.exp (-(D.γ₁ * r)) ≤ Real.exp (-((r - δg) * m)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : (r - δg) * m ≤ (r - δg) * D.γ₁ := mul_le_mul_of_nonneg_left hm1 hrd
    have h2 : 0 ≤ D.γ₁ * δg := mul_nonneg D.γ₁_pos.le hδ
    nlinarith
  have hE2 : Real.exp (-(D.γ₂ * (r - δg))) ≤ Real.exp (-((r - δg) * m)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : (r - δg) * m ≤ (r - δg) * D.γ₂ := mul_le_mul_of_nonneg_left hm2 hrd
    nlinarith
  have hA1 : S₁ * ((1 + r) * Real.exp (-(D.γ₁ * r)))
      ≤ S₁ * ((1 + r) * Real.exp (-((r - δg) * m))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE1 (by linarith)) hS₁0
  have hA2 : Ce * (tailK D.γ₂ D.δr * ((1 + (r - δg)) * Real.exp (-(D.γ₂ * (r - δg)))))
      ≤ Ce * (tailK D.γ₂ D.δr * ((1 + r) * Real.exp (-((r - δg) * m)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul (by linarith) hE2 (Real.exp_pos _).le (by linarith)) hK2) hCe0
  have hcA : (0 : ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
  have hcι : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  calc (Fintype.card A : ℝ) * (S₁ * ((1 + r) * Real.exp (-(D.γ₁ * r))))
        + Fintype.card ι * (Fintype.card A
          * (Ce * (tailK D.γ₂ D.δr * ((1 + (r - δg)) * Real.exp (-(D.γ₂ * (r - δg)))))))
      ≤ (Fintype.card A : ℝ) * (S₁ * ((1 + r) * Real.exp (-((r - δg) * m))))
        + Fintype.card ι * (Fintype.card A
          * (Ce * (tailK D.γ₂ D.δr * ((1 + r) * Real.exp (-((r - δg) * m)))))) :=
        add_le_add (mul_le_mul_of_nonneg_left hA1 hcA)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA2 hcA) hcι)
    _ = D.Cτ * ((1 + r) * Real.exp (-((r - δg) * m))) := by
        unfold Cτ; ring

/-- **Lemma 2.3.** For weights `wt i ≥ 0` of total at most `1`, momenta `qs i` and labels `x i`
(the functional `𝒯_N` is of this form), the difference of the weighted sums of the diagonal
entries of `δ_ε(E - Ĥ_q)` and `δ_ε(E - Ĥ_q^τ)` is at most
`(π ε²)⁻¹ sup_q ‖Ĥ_q - Ĥ_q^τ‖ ≤ (π ε²)⁻¹ C (1 + τ) e^{-(τ-δ) min(γ₁,γ₂)}`. -/
theorem errorTau (D : TBData ι A) {r δg : ℝ} (hδ : 0 ≤ δg) (hr : δg ≤ r)
    (g : ℂ → ℝ) (hg : ∀ ξ, 0 ≤ g ξ ∧ g ξ ≤ 1) (hg1 : ∀ ξ, ‖ξ‖ ≤ r - δg → g ξ = 1)
    (b : HilbertBasis D.toRModel.Lab ℂ H) {N : Type*} (s : Finset N) (wt : N → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ wt i) (hsum : ∑ i ∈ s, wt i ≤ 1) (qs : N → ℂ) (x : N → D.toRModel.Lab)
    {ε : ℝ} (hε : 0 < ε) (E : ℝ) :
    ‖∑ i ∈ s, (wt i : ℂ) * inner ℂ (b (x i))
          (cfc (fun y : ℝ ↦ gauss ε (E - y)) (D.toRModel.Hhat b (qs i)) (b (x i)))
        - ∑ i ∈ s, (wt i : ℂ) * inner ℂ (b (x i))
          (cfc (fun y : ℝ ↦ gauss ε (E - y)) ((D.trunc r g hg).toRModel.Hhat b (qs i)) (b (x i)))‖
      ≤ D.Cτ * ((1 + r) * Real.exp (-((r - δg) * min D.γ₁ D.γ₂))) / (Real.pi * ε ^ 2) := by
  have hC : 0 ≤ D.Cτ * ((1 + r) * Real.exp (-((r - δg) * min D.γ₁ D.γ₂))) :=
    (norm_nonneg _).trans (D.norm_Hhat_sub_trunc_le hδ hr g hg hg1 b 0)
  exact errorTau_first s wt hw hsum (fun i ↦ D.toRModel.Hhat b (qs i))
    (fun i ↦ (D.trunc r g hg).toRModel.Hhat b (qs i))
    (fun i ↦ D.toRModel.isSelfAdjoint_Hhat b (qs i))
    (fun i ↦ (D.trunc r g hg).toRModel.isSelfAdjoint_Hhat b (qs i))
    (fun i ↦ b (x i)) (fun i ↦ (b.orthonormal.1 (x i)).le) hε E hC
    fun i _ ↦ D.norm_Hhat_sub_trunc_le hδ hr g hg hg1 b (qs i)

end TBData

end DosProofs
