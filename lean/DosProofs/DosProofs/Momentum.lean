import DosProofs.Model
set_option linter.deprecated false
set_option linter.unusedSectionVars false

/-!
# Proposition 2.2: the reciprocal Hamiltonian intertwines the momentum Hamiltonian

`RModel.Htil M ψ j α p` is the momentum space Hamiltonian (2.29) applied to `ψ = (ψ_{kβ})`:
`∑_β h̃_{jβ}^{jα}(p) ψ_{jβ}(p) + ∑_{k ≠ j} ∑_β c_j c_k ∑_{G ∈ ℛ_j^*} e^{iG·τ_{jα}} ĥ_{kβ}^{jα}(p + G)
ψ_{kβ}(p + G)`, and `RModel.unfoldQ M q ψ x = ψ_{x.lay, x.orb}(q + ∑_t G_t)` is the unfolding
`𝓔_q`. For bounded quasi-periodic `ψ` (`ψ_{kβ}(p + G) = e^{-iG·τ_{kβ}} ψ_{kβ}(p)` for
`G ∈ ℛ_k^*`), `RModel.intertwine` is **Proposition 2.2**: for every label `(G, jα)`,
`(𝓔_q H̃ ψ)_{(G,jα)} = ∑_{(G',kβ)} [Ĥ_q]^{(G,jα)}_{(G',kβ)} (𝓔_q ψ)_{(G',kβ)}`, with the entries
(2.35) of `Ĥ_q`; the series converges absolutely.
-/

namespace DosProofs

open ComplexConjugate Complex Finset

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

/-- A sum over `K × X` with `K` finite, fibre by fibre. -/
theorem hasSum_prod_of_fintype {K X : Type*} [Fintype K] [DecidableEq K] (f : K × X → ℂ)
    (a : K → ℂ) (h : ∀ k, HasSum (fun x ↦ f (k, x)) (a k)) : HasSum f (∑ k, a k) := by
  have hk : ∀ k, HasSum (fun p : K × X ↦ if p.1 = k then f p else 0) (a k) := fun k ↦ by
    rw [← (Prod.mk_right_injective k).hasSum_iff]
    · convert h k using 1
      funext x
      simp
    · intro p hp
      have : p.1 ≠ k := fun he ↦ hp ⟨p.2, by rw [← he]⟩
      simp [this]
  have := hasSum_sum (s := univ) fun k _ ↦ hk k
  convert this using 1
  funext p
  simp

namespace RModel

variable (M : RModel ι A)

/-- `ψ` is quasi-periodic: `ψ_{kβ}(p + G) = e^{-iG·τ_{kβ}} ψ_{kβ}(p)` for `G ∈ ℛ_k^*`. -/
def QP (ψ : ι → A → ℂ → ℂ) : Prop :=
  ∀ k β p, ∀ G ∈ M.Λ k, ψ k β (p + G) = exp (-(I * (dot G (M.τ k β) : ℂ))) * ψ k β p

/-- The momentum space Hamiltonian (2.29) applied to `ψ`, at the momentum `p`. -/
noncomputable def Htil (ψ : ι → A → ℂ → ℂ) (j : ι) (α : A) (p : ℂ) : ℂ :=
  ∑ β, M.intra j α β p * ψ j β p
    + ∑ kβ : {k // k ≠ j} × A, ∑' G : M.Λ j, M.c j * M.c kβ.1.1
        * exp (I * (dot (G : ℂ) (M.τ j α) : ℂ)) * M.inter j α kβ.1.1 kβ.2 (p + G)
        * ψ kβ.1.1 kβ.2 (p + G)

/-- The unfolding `(𝓔_q ψ)_{(G,jα)} = ψ_{jα}(q + ∑_t G_t)`. -/
noncomputable def unfoldQ (q : ℂ) (ψ : ι → A → ℂ → ℂ) (x : M.Lab) : ℂ :=
  ψ x.1.lay x.1.orb (q + ∑ t, x.1.G t)

/-- `G + e_j g - e_k G_k`. -/
def shiftG (G : ι → ℂ) (j k : ι) (g : ℂ) (t : ι) : ℂ :=
  G t + (Pi.single j g : ι → ℂ) t - (Pi.single k (G k) : ι → ℂ) t

/-- The labels reached from `x = (G, jα)`: `(G, jβ)` and `(G + e_j g - e_k G_k, kβ)`. -/
def reach (x : M.Lab) : A ⊕ (({k // k ≠ x.1.lay} × A) × M.Λ x.1.lay) → M.Lab
  | .inl β => ⟨⟨x.1.lay, x.1.G, β⟩, x.2.1, x.2.2⟩
  | .inr (kβ, g) =>
      ⟨⟨kβ.1.1, shiftG x.1.G x.1.lay kβ.1.1 g, kβ.2⟩,
        fun t ↦ by
          unfold shiftG
          refine sub_mem (add_mem (x.2.1 t) ?_) ?_
          · by_cases ht : t = x.1.lay
            · subst ht; rw [Pi.single_eq_same]; exact g.2
            · rw [Pi.single_eq_of_ne ht]; exact zero_mem _
          · by_cases ht : t = kβ.1.1
            · subst ht; rw [Pi.single_eq_same]; exact x.2.1 _
            · rw [Pi.single_eq_of_ne ht]; exact zero_mem _,
        by
          show shiftG x.1.G x.1.lay kβ.1.1 g kβ.1.1 = 0
          unfold shiftG
          rw [Pi.single_eq_of_ne kβ.1.2, Pi.single_eq_same]; ring⟩

theorem reach_G_lay (x : M.Lab) (kβ : {k // k ≠ x.1.lay} × A) (g : M.Λ x.1.lay) :
    (M.reach x (.inr (kβ, g))).1.G x.1.lay = g := by
  show shiftG x.1.G x.1.lay kβ.1.1 g x.1.lay = g
  unfold shiftG
  rw [x.2.2, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm kβ.1.2)]; ring

theorem reach_sum (x : M.Lab) (kβ : {k // k ≠ x.1.lay} × A) (g : M.Λ x.1.lay) :
    ∑ t, (M.reach x (.inr (kβ, g))).1.G t = ∑ t, x.1.G t + g - x.1.G kβ.1.1 := by
  show ∑ t, shiftG x.1.G x.1.lay kβ.1.1 g t = _
  unfold shiftG
  simp only [sum_sub_distrib, sum_add_distrib, Finset.sum_pi_single', mem_univ, if_true]

theorem reach_injective (x : M.Lab) : Function.Injective (M.reach x) := by
  rintro (β | ⟨kβ, g⟩) (β' | ⟨kβ', g'⟩) h
  · have := congrArg (fun y : M.Lab ↦ y.1.orb) h
    simp only [reach] at this
    rw [this]
  · have := congrArg (fun y : M.Lab ↦ y.1.lay) h
    simp only [reach] at this
    exact absurd this.symm kβ'.1.2
  · have := congrArg (fun y : M.Lab ↦ y.1.lay) h
    simp only [reach] at this
    exact absurd this kβ.1.2
  · have h1 := congrArg (fun y : M.Lab ↦ y.1.lay) h
    have h2 := congrArg (fun y : M.Lab ↦ y.1.orb) h
    have h3 := congrArg (fun y : M.Lab ↦ y.1.G x.1.lay) h
    rw [M.reach_G_lay, M.reach_G_lay] at h3
    simp only [reach] at h1 h2
    have hk : kβ = kβ' := Prod.ext (Subtype.ext h1) h2
    subst hk
    rw [Subtype.ext h3]

open Classical in
/-- The nonzero entries of the row `x` of (2.35) are in the columns `reach x`. -/
theorem entry_eq_zero_of_notMem (x y : M.Lab) (hy : y ∉ Set.range (M.reach x)) (q : ℂ) :
    M.entry q x.1 y.1 = 0 := by
  unfold Hopping.entry
  by_cases hl : x.1.lay = y.1.lay
  · rw [if_pos hl]
    by_cases hG : x.1.G = y.1.G
    · exfalso
      refine hy ⟨.inl y.1.orb, Subtype.ext (Label.ext' hl hG rfl)⟩
    · rw [if_neg hG]
  · rw [if_neg hl]
    by_cases hc : ∀ t, t ≠ x.1.lay → t ≠ y.1.lay → y.1.G t = x.1.G t
    · exfalso
      refine hy ⟨.inr ((⟨y.1.lay, Ne.symm hl⟩, y.1.orb), ⟨y.1.G x.1.lay, y.2.1 _⟩),
        Subtype.ext (Label.ext' rfl (funext fun t ↦ ?_) rfl)⟩
      show shiftG x.1.G x.1.lay y.1.lay (y.1.G x.1.lay) t = y.1.G t
      unfold shiftG
      by_cases htx : t = x.1.lay
      · subst htx; rw [Pi.single_eq_same, Pi.single_eq_of_ne hl, x.2.2]; ring
      · by_cases hty : t = y.1.lay
        · subst hty; rw [Pi.single_eq_same, Pi.single_eq_of_ne htx, y.2.2]; ring
        · rw [Pi.single_eq_of_ne htx, Pi.single_eq_of_ne hty, hc t htx hty]; ring
    · rw [if_neg hc]

open Classical in
theorem entry_reach_inl (x : M.Lab) (β : A) (q : ℂ) :
    M.entry q x.1 (M.reach x (.inl β)).1 = M.intra x.1.lay x.1.orb β (q + ∑ t, x.1.G t) := by
  have h1 : (M.reach x (.inl β)).1 = ⟨x.1.lay, x.1.G, β⟩ := rfl
  unfold Hopping.entry
  rw [h1, if_pos rfl, if_pos rfl]

open Classical in
theorem entry_reach_inr (x : M.Lab) (kβ : {k // k ≠ x.1.lay} × A) (g : M.Λ x.1.lay) (q : ℂ) :
    M.entry q x.1 (M.reach x (.inr (kβ, g))).1
      = M.c x.1.lay * M.c kβ.1.1
        * exp (I * (dot (g : ℂ) (M.τ x.1.lay x.1.orb) - dot (x.1.G kβ.1.1) (M.τ kβ.1.1 kβ.2)))
        * M.inter x.1.lay x.1.orb kβ.1.1 kβ.2 (q + g + ∑ t, x.1.G t) := by
  unfold Hopping.entry
  have hl : x.1.lay ≠ (M.reach x (.inr (kβ, g))).1.lay := Ne.symm kβ.1.2
  rw [if_neg hl, if_pos]
  · rw [M.reach_G_lay]
    rfl
  · intro t htx htk
    show shiftG x.1.G x.1.lay kβ.1.1 g t = x.1.G t
    unfold shiftG
    rw [Pi.single_eq_of_ne htx, Pi.single_eq_of_ne (show t ≠ kβ.1.1 from htk)]; ring

/-- **Proposition 2.2.** For bounded quasi-periodic `ψ`, every row of `Ĥ_q` applied to `𝓔_q ψ`
converges absolutely, to `(𝓔_q H̃ ψ)_{(G,jα)} = (H̃ψ)_{jα}(q + ∑_t G_t)`. -/
theorem intertwine (q : ℂ) (ψ : ι → A → ℂ → ℂ) (hqp : M.QP ψ) {B : ℝ}
    (hB : ∀ k β p, ‖ψ k β p‖ ≤ B) (x : M.Lab) :
    HasSum (fun y : M.Lab ↦ M.entry q x.1 y.1 * M.unfoldQ q ψ y)
      (M.Htil ψ x.1.lay x.1.orb (q + ∑ t, x.1.G t)) := by
  set f : M.Lab → ℂ := fun y ↦ M.entry q x.1 y.1 * M.unfoldQ q ψ y with hf
  have hS : Summable f := by
    refine Summable.of_norm_bounded ((M.schurBound q).summable_row x |>.mul_right B) fun y ↦ ?_
    rw [hf, norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _ _ _) (norm_nonneg _)
  have hsupp : ∀ y ∉ Set.range (M.reach x), f y = 0 := fun y hy ↦ by
    rw [hf]; simp only; rw [M.entry_eq_zero_of_notMem x y hy q, zero_mul]
  rw [← (M.reach_injective x).hasSum_iff hsupp]
  have hS' : Summable (f ∘ M.reach x) := hS.comp_injective (M.reach_injective x)
  -- the interlayer terms
  have hterm : ∀ (kβ : {k // k ≠ x.1.lay} × A) (g : M.Λ x.1.lay),
      f (M.reach x (.inr (kβ, g)))
        = M.c x.1.lay * M.c kβ.1.1 * exp (I * (dot (g : ℂ) (M.τ x.1.lay x.1.orb) : ℂ))
          * M.inter x.1.lay x.1.orb kβ.1.1 kβ.2 (q + ∑ t, x.1.G t + g)
          * ψ kβ.1.1 kβ.2 (q + ∑ t, x.1.G t + g) := fun kβ g ↦ by
    rw [hf]
    simp only [unfoldQ]
    rw [show (M.reach x (.inr (kβ, g))).1.lay = kβ.1.1 from rfl,
      show (M.reach x (.inr (kβ, g))).1.orb = kβ.2 from rfl, M.entry_reach_inr, M.reach_sum]
    have hqp' := hqp kβ.1.1 kβ.2 (q + (∑ t, x.1.G t + g - x.1.G kβ.1.1)) (x.1.G kβ.1.1)
      (x.2.1 _)
    rw [show q + (∑ t, x.1.G t + g - x.1.G kβ.1.1) + x.1.G kβ.1.1 = q + ∑ t, x.1.G t + g by
      ring] at hqp'
    rw [hqp', show q + g + ∑ t, x.1.G t = q + ∑ t, x.1.G t + g by ring]
    have he : exp (I * ((dot (g : ℂ) (M.τ x.1.lay x.1.orb) : ℂ)
        - (dot (x.1.G kβ.1.1) (M.τ kβ.1.1 kβ.2) : ℂ)))
        = exp (I * (dot (g : ℂ) (M.τ x.1.lay x.1.orb) : ℂ))
          * exp (-(I * (dot (x.1.G kβ.1.1) (M.τ kβ.1.1 kβ.2) : ℂ))) := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [he]
    ring
  unfold Htil
  refine HasSum.sum (f := f ∘ M.reach x) ?_ ?_
  · have e : (f ∘ M.reach x) ∘ Sum.inl = fun β ↦ M.intra x.1.lay x.1.orb β (q + ∑ t, x.1.G t)
        * ψ x.1.lay β (q + ∑ t, x.1.G t) := funext fun β ↦ by
      simp only [Function.comp, hf, unfoldQ]
      rw [M.entry_reach_inl]
      rfl
    rw [e]
    exact hasSum_fintype _
  · refine hasSum_prod_of_fintype _ _ fun kβ ↦ ?_
    have hs : Summable fun g : M.Λ x.1.lay ↦ ((f ∘ M.reach x) ∘ Sum.inr) (kβ, g) :=
      (hS'.comp_injective Sum.inr_injective).comp_injective (Prod.mk_right_injective kβ)
    have e : (fun g : M.Λ x.1.lay ↦ ((f ∘ M.reach x) ∘ Sum.inr) (kβ, g))
        = fun g : M.Λ x.1.lay ↦ M.c x.1.lay * M.c kβ.1.1
          * exp (I * (dot (g : ℂ) (M.τ x.1.lay x.1.orb) : ℂ))
          * M.inter x.1.lay x.1.orb kβ.1.1 kβ.2 (q + ∑ t, x.1.G t + g)
          * ψ kβ.1.1 kβ.2 (q + ∑ t, x.1.G t + g) := funext fun g ↦ hterm kβ g
    rw [e] at hs ⊢
    exact hs.hasSum

end RModel

end DosProofs
