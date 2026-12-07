import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Covariance of the entries of the reciprocal Hamiltonian (Lemma S2.1, entry level)

The plane is identified with `ℂ`, and `dot a b` is the Euclidean inner product. A label
`x = (G, sβ)` has a layer `x.lay = s`, reciprocal lattice vectors `x.G t`, one for each layer `t`
(the component `x.G s` of its own layer plays no role and is `0` for the labels of the
manuscript), and an orbital `x.orb = β`.

`Hopping.entry M q x y` is the entry `[Ĥ_q]^x_y` of (2.35): for two labels of the same layer it
is `δ_{G,G'} h̃(q + ∑ G_t)`, and for labels of two different layers `s ≠ t` it is
`δ (third components) c_s c_t e^{i(G'_s·τ_{sα} - G_t·τ_{tβ})} ĥ(q + G'_s + ∑ G_u)`.
The functions `M.intra` and `M.inter` are arbitrary, so the statements cover `Ĥ_q` and the
truncated `Ĥ_q^τ` (whose interlayer functions carry the factor `g_τ` at the same momentum).

* `intra_quasiperiodic`: a lattice Fourier sum `h̃(p) = ∑_R e^{-ip·(R+τ_α-τ_β)} h_R` satisfies
  `h̃(p - g) = e^{ig·(τ_α-τ_β)} h̃(p)` when `e^{ig·R} = 1` for all `R`.
* `entry_shift`: eq. (S2.x) `[Ĥ_q]^{Φx}_{Φy} = e^{ig_s·τ_{sα}} e^{-ig_t·τ_{tβ}} [Ĥ_{q+∑g}]^x_y`.
* `conj_entry_shift`: the entry of `V^* Ĥ_q V` is the entry of `Ĥ_{q+∑g}`, where
  `V e_x = e^{ig_s·τ_{sβ}} e_{Φx}`.
-/

namespace DosProofs

open Complex Finset

/-- The Euclidean inner product of the plane, identified with `ℂ`. -/
def dot (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im

theorem dot_add_left (a b c : ℂ) : dot (a + b) c = dot a c + dot b c := by
  simp only [dot, add_re, add_im]; ring

theorem dot_sub_left (a b c : ℂ) : dot (a - b) c = dot a c - dot b c := by
  simp only [dot, sub_re, sub_im]; ring

theorem dot_add_right (a b c : ℂ) : dot a (b + c) = dot a b + dot a c := by
  simp only [dot, add_re, add_im]; ring

theorem dot_sub_right (a b c : ℂ) : dot a (b - c) = dot a b - dot a c := by
  simp only [dot, sub_re, sub_im]; ring

/-- A label `(G, sβ)`. -/
structure Label (ι A : Type*) where
  /-- the layer `s` -/
  lay : ι
  /-- the reciprocal lattice vectors `G_t` -/
  G : ι → ℂ
  /-- the orbital `β` -/
  orb : A

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]

/-- The map `Φ` of Lemma S2.1: add `g t` to the component of every layer `t ≠ s`. -/
def Label.shift (g : ι → ℂ) (x : Label ι A) : Label ι A where
  lay := x.lay
  G := fun t ↦ if t = x.lay then x.G t else x.G t + g t
  orb := x.orb

omit [Fintype ι] in
@[simp] theorem Label.shift_lay (g : ι → ℂ) (x : Label ι A) : (x.shift g).lay = x.lay := rfl

omit [Fintype ι] in
@[simp] theorem Label.shift_orb (g : ι → ℂ) (x : Label ι A) : (x.shift g).orb = x.orb := rfl

omit [Fintype ι] in
theorem Label.shift_G_of_ne (g : ι → ℂ) (x : Label ι A) {t : ι} (h : t ≠ x.lay) :
    (x.shift g).G t = x.G t + g t := by
  simp [Label.shift, h]

theorem Label.sum_shift_G (g : ι → ℂ) (x : Label ι A) :
    ∑ t, (x.shift g).G t = ∑ t, x.G t + ∑ t, g t - g x.lay := by
  have h : ∀ t, (x.shift g).G t = x.G t + g t - (if t = x.lay then g x.lay else 0) := by
    intro t
    by_cases ht : t = x.lay
    · subst ht; simp [Label.shift]
    · simp [Label.shift, ht]
  simp only [h, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

/-- The data of the reciprocal Hamiltonian: orbital shifts `τ_{jα}`, constants `c_j^*`,
intralayer functions `h̃_{jβ}^{jα}` and interlayer functions `ĥ_{kβ}^{jα}`. -/
structure Hopping (ι A : Type*) where
  /-- `τ_{jα}` -/
  τ : ι → A → ℂ
  /-- `c_j^*` -/
  c : ι → ℂ
  /-- `h̃_{jβ}^{jα}`, with the arguments `j α β` -/
  intra : ι → A → A → ℂ → ℂ
  /-- `ĥ_{kβ}^{jα}`, with the arguments `j α k β` -/
  inter : ι → A → ι → A → ℂ → ℂ

open Classical in
/-- The entry `[Ĥ_q]^x_y` of (2.35), row label `x = (G, sα)`, column label `y = (G', tβ)`. -/
noncomputable def Hopping.entry (M : Hopping ι A) (q : ℂ) (x y : Label ι A) : ℂ :=
  if x.lay = y.lay then
    if x.G = y.G then M.intra x.lay x.orb y.orb (q + ∑ t, x.G t) else 0
  else
    if ∀ t, t ≠ x.lay → t ≠ y.lay → y.G t = x.G t then
      M.c x.lay * M.c y.lay
        * exp (I * (dot (y.G x.lay) (M.τ x.lay x.orb) - dot (x.G y.lay) (M.τ y.lay y.orb)))
        * M.inter x.lay x.orb y.lay y.orb (q + y.G x.lay + ∑ t, x.G t)
    else 0

/-- A lattice Fourier sum is quasi-periodic: if `e^{ig·R} = 1` for all lattice vectors `R`, then
`h̃(p - g) = e^{ig·(τ_α - τ_β)} h̃(p)`. The sum is over an arbitrary index type `𝓡` with positions
`pos R`, so it covers the full lattice and the truncated set `ℛ_{jτ}`. -/
theorem intra_quasiperiodic {𝓡 : Type*} (pos : 𝓡 → ℂ) (h : 𝓡 → ℂ) (δ g : ℂ)
    (hg : ∀ R, exp (I * dot g (pos R)) = 1) (p : ℂ) :
    ∑' R, exp (-(I * dot (p - g) (pos R + δ))) * h R
      = exp (I * dot g δ) * ∑' R, exp (-(I * dot p (pos R + δ))) * h R := by
  rw [← tsum_mul_left]
  refine tsum_congr fun R ↦ ?_
  have h1 : exp (-(I * dot (p - g) (pos R + δ)))
      = exp (I * dot g δ) * exp (-(I * dot p (pos R + δ))) := by
    rw [← mul_one (exp (I * dot g δ)), ← hg R, ← exp_add, ← exp_add]
    congr 1
    rw [dot_sub_left, dot_add_right g]
    push_cast
    ring
  rw [h1, mul_assoc]

/-- **Lemma S2.1, entries.** Let `g t` be a vector for each layer, and let the intralayer
functions be quasi-periodic with respect to `g s` (see `intra_quasiperiodic`). Then
`[Ĥ_q]^{Φx}_{Φy} = e^{ig_s·τ_{sα}} e^{-ig_t·τ_{tβ}} [Ĥ_{q+∑g}]^x_y` for all labels
`x = (G, sα)` and `y = (G', tβ)`. -/
theorem entry_shift (M : Hopping ι A) (g : ι → ℂ) (q : ℂ) (x y : Label ι A)
    (hper : ∀ s α β p, M.intra s α β (p - g s)
      = exp (I * dot (g s) (M.τ s α - M.τ s β)) * M.intra s α β p) :
    M.entry q (x.shift g) (y.shift g)
      = exp (I * dot (g x.lay) (M.τ x.lay x.orb)) * exp (-(I * dot (g y.lay) (M.τ y.lay y.orb)))
        * M.entry (q + ∑ t, g t) x y := by
  classical
  unfold Hopping.entry
  simp only [Label.shift_lay, Label.shift_orb]
  by_cases hl : x.lay = y.lay
  · -- two labels of the same layer
    have hG : (x.shift g).G = (y.shift g).G ↔ x.G = y.G := by
      constructor
      · intro h
        funext t
        have ht := congrFun h t
        by_cases hts : t = x.lay
        · simpa [Label.shift, hts, ← hl] using ht
        · have hty : t ≠ y.lay := hl ▸ hts
          rw [Label.shift_G_of_ne g x hts, Label.shift_G_of_ne g y hty] at ht
          exact add_right_cancel ht
      · intro h
        funext t
        simp [Label.shift, h, hl]
    simp only [hl, ite_true, hG]
    by_cases hxy : x.G = y.G
    · simp only [hxy, ite_true]
      have hsum : q + ∑ t, (y.shift g).G t = (q + ∑ t, g t + ∑ t, y.G t) - g y.lay := by
        rw [Label.sum_shift_G]; ring
      rw [← hxy] at hsum ⊢
      rw [show ∑ t, (x.shift g).G t = ∑ t, x.G t + ∑ t, g t - g x.lay from
        Label.sum_shift_G g x]
      rw [show q + (∑ t, x.G t + ∑ t, g t - g x.lay) = (q + ∑ t, g t + ∑ t, x.G t) - g x.lay by
        ring, ← hl, hper, dot_sub_right, ← exp_add]
      congr 2
      push_cast
      ring
    · simp [hxy]
  · -- two labels of different layers
    have hlx : x.lay ≠ y.lay := hl
    have hthird : (∀ t, t ≠ x.lay → t ≠ y.lay → (y.shift g).G t = (x.shift g).G t)
        ↔ ∀ t, t ≠ x.lay → t ≠ y.lay → y.G t = x.G t := by
      refine forall_congr' fun t ↦ forall_congr' fun h1 ↦ forall_congr' fun h2 ↦ ?_
      rw [Label.shift_G_of_ne g y h2, Label.shift_G_of_ne g x h1]
      exact add_left_inj _
    simp only [hl, ite_false, hthird]
    by_cases h3 : ∀ t, t ≠ x.lay → t ≠ y.lay → y.G t = x.G t
    · simp only [eq_true h3, ite_true]
      rw [Label.shift_G_of_ne g y hlx, Label.shift_G_of_ne g x (Ne.symm hlx),
        Label.sum_shift_G]
      rw [show q + (y.G x.lay + g x.lay) + (∑ t, x.G t + ∑ t, g t - g x.lay)
        = q + ∑ t, g t + y.G x.lay + ∑ t, x.G t by ring]
      rw [dot_add_left, dot_add_left]
      have he : exp (I * (((dot (y.G x.lay) (M.τ x.lay x.orb) + dot (g x.lay) (M.τ x.lay x.orb)
          : ℝ) : ℂ) - ((dot (x.G y.lay) (M.τ y.lay y.orb) + dot (g y.lay) (M.τ y.lay y.orb)
          : ℝ) : ℂ)))
          = exp (I * dot (g x.lay) (M.τ x.lay x.orb))
            * exp (-(I * dot (g y.lay) (M.τ y.lay y.orb)))
            * exp (I * (dot (y.G x.lay) (M.τ x.lay x.orb) - dot (x.G y.lay) (M.τ y.lay y.orb))) := by
        rw [← exp_add, ← exp_add]
        congr 1
        push_cast
        ring
      rw [he]
      ring
    · simp only [eq_false h3, ite_false, mul_zero]

/-- **Lemma S2.1, the relation `Ĥ_{q+∑g} = V^* Ĥ_q V` for the entries.** With
`V e_x = e^{ig_s·τ_{sβ}} e_{Φx}`, the entry of `V^* Ĥ_q V` at `x`, `y` is
`e^{-ig_s·τ_{sα}} e^{ig_t·τ_{tβ}} [Ĥ_q]^{Φx}_{Φy}`, and this is `[Ĥ_{q+∑g}]^x_y`. -/
theorem conj_entry_shift (M : Hopping ι A) (g : ι → ℂ) (q : ℂ) (x y : Label ι A)
    (hper : ∀ s α β p, M.intra s α β (p - g s)
      = exp (I * dot (g s) (M.τ s α - M.τ s β)) * M.intra s α β p) :
    exp (-(I * dot (g x.lay) (M.τ x.lay x.orb))) * exp (I * dot (g y.lay) (M.τ y.lay y.orb))
        * M.entry q (x.shift g) (y.shift g)
      = M.entry (q + ∑ t, g t) x y := by
  rw [entry_shift M g q x y hper]
  have h1 : exp (-(I * dot (g x.lay) (M.τ x.lay x.orb))) * exp (I * dot (g x.lay) (M.τ x.lay x.orb))
      = 1 := by rw [← exp_add]; simp
  have h2 : exp (I * dot (g y.lay) (M.τ y.lay y.orb)) * exp (-(I * dot (g y.lay) (M.τ y.lay y.orb)))
      = 1 := by rw [← exp_add]; simp
  calc _ = (exp (-(I * dot (g x.lay) (M.τ x.lay x.orb)))
            * exp (I * dot (g x.lay) (M.τ x.lay x.orb)))
          * (exp (I * dot (g y.lay) (M.τ y.lay y.orb))
            * exp (-(I * dot (g y.lay) (M.τ y.lay y.orb))))
          * M.entry (q + ∑ t, g t) x y := by ring
    _ = _ := by rw [h1, h2]; ring

end DosProofs
