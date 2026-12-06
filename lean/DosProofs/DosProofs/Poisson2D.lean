import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Group.FundamentalDomain
import DosProofs.CellIntegral
import DosProofs.Unfolding

/-!
# The Poisson summation formula on a lattice of the plane

For a layer `t` with the lattice `ℛ_t = {n₁ a₁ + n₂ a₂}` and its reciprocal lattice
`ℛ_t^* = {m₁ b₁ + m₂ b₂}`, and a continuous function `g` on the plane with
`|g(x)| ≤ C e^{-γ‖x‖}`,

  `∑_{R ∈ ℛ_t} g(u + R) = |Γ_t|⁻¹ ∑_{G ∈ ℛ_t^*} (∫ g(y) e^{-iG·y} dy) e^{iG·u}`

for every `u`, if the coefficients on the right are absolutely summable
(`TBData.poisson`). The left side is a continuous `ℛ_t`-periodic function of `u`; its Fourier
coefficients are computed by unfolding the integral over the plane, and the series converges to
the function by the theorem on Fourier series with summable coefficients on the torus
(`UnitAddTorus.hasSum_mFourier_series_apply_of_summable` of Mathlib).

This is the Poisson summation formula used in the proof of Proposition 2.1.
-/

namespace DosProofs

open Complex ComplexConjugate MeasureTheory Filter Topology

theorem dot_real_mul_right (b a : ℂ) (x : ℝ) : dot b ((x : ℂ) * a) = x * dot b a := by
  simp [dot]; ring

/-- A vector orthogonal to two linearly independent vectors is zero. -/
theorem eq_zero_of_dot_eq_zero {b₁ b₂ z : ℂ} (h : (conj b₁ * b₂).im ≠ 0) (h1 : dot b₁ z = 0)
    (h2 : dot b₂ z = 0) : z = 0 := by
  have hd : (conj b₁ * b₂).im = b₁.re * b₂.im - b₁.im * b₂.re := by simp; ring
  rw [hd] at h
  unfold dot at h1 h2
  have e1 : z.re * (b₁.re * b₂.im - b₁.im * b₂.re) = 0 := by
    linear_combination b₂.im * h1 - b₁.im * h2
  have e2 : z.im * (b₁.re * b₂.im - b₁.im * b₂.re) = 0 := by
    linear_combination b₁.re * h2 - b₂.re * h1
  exact Complex.ext ((mul_eq_zero.mp e1).resolve_right h) ((mul_eq_zero.mp e2).resolve_right h)

namespace TBData

variable {ι A : Type*}

/-- The first lattice coordinate of a point of the plane: `y = co₁ y · a₁ + co₂ y · a₂`. -/
noncomputable def co₁ (D : TBData ι A) (t : ι) (y : ℂ) : ℝ := dot (D.b₁ t) y / (2 * Real.pi)

/-- The second lattice coordinate of a point of the plane. -/
noncomputable def co₂ (D : TBData ι A) (t : ι) (y : ℂ) : ℝ := dot (D.b₂ t) y / (2 * Real.pi)

theorem co₁_real (D : TBData ι A) (t : ι) (x y : ℝ) :
    D.co₁ t ((x : ℂ) * D.a₁ t + (y : ℂ) * D.a₂ t) = x := by
  have := Real.pi_pos
  rw [co₁, dot_add_right, dot_real_mul_right, dot_real_mul_right, D.dual₁₁, D.dual₁₂]
  field_simp
  ring

theorem co₂_real (D : TBData ι A) (t : ι) (x y : ℝ) :
    D.co₂ t ((x : ℂ) * D.a₁ t + (y : ℂ) * D.a₂ t) = y := by
  have := Real.pi_pos
  rw [co₂, dot_add_right, dot_real_mul_right, dot_real_mul_right, D.dual₂₁, D.dual₂₂]
  field_simp
  ring

theorem co₁_add (D : TBData ι A) (t : ι) (y z : ℂ) : D.co₁ t (y + z) = D.co₁ t y + D.co₁ t z := by
  rw [co₁, co₁, co₁, dot_add_right, add_div]

theorem co₂_add (D : TBData ι A) (t : ι) (y z : ℂ) : D.co₂ t (y + z) = D.co₂ t y + D.co₂ t z := by
  rw [co₂, co₂, co₂, dot_add_right, add_div]

theorem pt_eq_real (a b : ℂ) (n : ℤ × ℤ) :
    pt a b n = (((n.1 : ℝ) : ℂ)) * a + (((n.2 : ℝ) : ℂ)) * b := by
  simp [pt]

theorem co₁_pt (D : TBData ι A) (t : ι) (n : ℤ × ℤ) : D.co₁ t (pt (D.a₁ t) (D.a₂ t) n) = n.1 := by
  rw [pt_eq_real, co₁_real]

theorem co₂_pt (D : TBData ι A) (t : ι) (n : ℤ × ℤ) : D.co₂ t (pt (D.a₁ t) (D.a₂ t) n) = n.2 := by
  rw [pt_eq_real, co₂_real]

/-- Expansion of a point of the plane in the basis of the lattice. -/
theorem expand (D : TBData ι A) (t : ι) (y : ℂ) :
    y = (D.co₁ t y : ℂ) * D.a₁ t + (D.co₂ t y : ℂ) * D.a₂ t := by
  have hpi := Real.pi_pos
  have key : y - ((D.co₁ t y : ℂ) * D.a₁ t + (D.co₂ t y : ℂ) * D.a₂ t) = 0 := by
    refine eq_zero_of_dot_eq_zero (D.hB t) ?_ ?_
    · rw [dot_sub_right, dot_add_right, dot_real_mul_right, dot_real_mul_right, D.dual₁₁,
        D.dual₁₂, co₁]
      field_simp
      ring
    · rw [dot_sub_right, dot_add_right, dot_real_mul_right, dot_real_mul_right, D.dual₂₁,
        D.dual₂₂, co₂]
      field_simp
      ring
  exact sub_eq_zero.mp key

theorem continuous_co₁ (D : TBData ι A) (t : ι) : Continuous (D.co₁ t) := by
  unfold co₁ dot
  fun_prop

theorem continuous_co₂ (D : TBData ι A) (t : ι) : Continuous (D.co₂ t) := by
  unfold co₂ dot
  fun_prop

/-- The cell `A (0,1]²` of the lattice `ℛ_t`. -/
def tile (D : TBData ι A) (t : ι) : Set ℂ :=
  (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * D.a₁ t + (p.2 : ℂ) * D.a₂ t) '' (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1)

theorem mem_tile (D : TBData ι A) (t : ι) (y : ℂ) :
    y ∈ D.tile t ↔ D.co₁ t y ∈ Set.Ioc (0 : ℝ) 1 ∧ D.co₂ t y ∈ Set.Ioc (0 : ℝ) 1 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [co₁_real, co₂_real]
    exact hp
  · intro h
    exact ⟨(D.co₁ t y, D.co₂ t y), h, (D.expand t y).symm⟩

theorem measurableSet_tile (D : TBData ι A) (t : ι) : MeasurableSet (D.tile t) := by
  have : D.tile t = (D.co₁ t ⁻¹' Set.Ioc 0 1) ∩ (D.co₂ t ⁻¹' Set.Ioc 0 1) := by
    ext y
    rw [mem_tile]
    rfl
  rw [this]
  exact ((D.continuous_co₁ t).measurable measurableSet_Ioc).inter
    ((D.continuous_co₂ t).measurable measurableSet_Ioc)

/-- The lattice `ℛ_t` as a subgroup of the plane. -/
noncomputable def latt (D : TBData ι A) (t : ι) : AddSubgroup ℂ := (ptHom (D.a₁ t) (D.a₂ t)).range

instance countable_latt (D : TBData ι A) (t : ι) : Countable (D.latt t) :=
  (Set.countable_range (ptHom (D.a₁ t) (D.a₂ t))).to_subtype

theorem pt_injective (D : TBData ι A) (t : ι) : Function.Injective (pt (D.a₁ t) (D.a₂ t)) := by
  intro m n h
  have h1 := congrArg (D.co₁ t) h
  have h2 := congrArg (D.co₂ t) h
  rw [co₁_pt, co₁_pt] at h1
  rw [co₂_pt, co₂_pt] at h2
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- The lattice coordinates `ℤ² ≃ ℛ_t`. -/
noncomputable def lattEquiv (D : TBData ι A) (t : ι) : ℤ × ℤ ≃ D.latt t :=
  Equiv.ofBijective (fun n ↦ ⟨pt (D.a₁ t) (D.a₂ t) n, ⟨n, rfl⟩⟩)
    ⟨fun _ _ h ↦ D.pt_injective t (congrArg Subtype.val h), fun ⟨_, n, hn⟩ ↦ ⟨n, Subtype.ext hn⟩⟩

theorem lattEquiv_coe (D : TBData ι A) (t : ι) (n : ℤ × ℤ) :
    ((D.lattEquiv t n : D.latt t) : ℂ) = pt (D.a₁ t) (D.a₂ t) n := rfl

/-- The cell is a fundamental domain of the lattice. -/
theorem isAddFundamentalDomain_tile (D : TBData ι A) (t : ι) :
    IsAddFundamentalDomain (D.latt t) (D.tile t) volume := by
  refine IsAddFundamentalDomain.mk' (D.measurableSet_tile t).nullMeasurableSet fun y ↦ ?_
  have hmem : ∀ n : ℤ × ℤ, (D.lattEquiv t n : D.latt t) +ᵥ y ∈ D.tile t
      ↔ n = (1 - ⌈D.co₁ t y⌉, 1 - ⌈D.co₂ t y⌉) := by
    intro n
    have hv : (D.lattEquiv t n : D.latt t) +ᵥ y = pt (D.a₁ t) (D.a₂ t) n + y := rfl
    rw [hv, mem_tile, co₁_add, co₂_add, co₁_pt, co₂_pt, Set.mem_Ioc, Set.mem_Ioc, Prod.ext_iff]
    have e1 : (0 < (n.1 : ℝ) + D.co₁ t y ∧ (n.1 : ℝ) + D.co₁ t y ≤ 1)
        ↔ n.1 = 1 - ⌈D.co₁ t y⌉ := by
      rw [show n.1 = 1 - ⌈D.co₁ t y⌉ ↔ ⌈D.co₁ t y⌉ = 1 - n.1 from
        ⟨fun h ↦ by omega, fun h ↦ by omega⟩, Int.ceil_eq_iff]
      push_cast
      constructor
      · rintro ⟨h1, h2⟩; constructor <;> linarith
      · rintro ⟨h1, h2⟩; constructor <;> linarith
    have e2 : (0 < (n.2 : ℝ) + D.co₂ t y ∧ (n.2 : ℝ) + D.co₂ t y ≤ 1)
        ↔ n.2 = 1 - ⌈D.co₂ t y⌉ := by
      rw [show n.2 = 1 - ⌈D.co₂ t y⌉ ↔ ⌈D.co₂ t y⌉ = 1 - n.2 from
        ⟨fun h ↦ by omega, fun h ↦ by omega⟩, Int.ceil_eq_iff]
      push_cast
      constructor
      · rintro ⟨h1, h2⟩; constructor <;> linarith
      · rintro ⟨h1, h2⟩; constructor <;> linarith
    rw [e1, e2]
  refine ⟨D.lattEquiv t (1 - ⌈D.co₁ t y⌉, 1 - ⌈D.co₂ t y⌉), (hmem _).mpr rfl, fun g hg ↦ ?_⟩
  obtain ⟨n, rfl⟩ := (D.lattEquiv t).surjective g
  rw [(hmem n).mp hg]

/-- **Unfolding of an integral over the plane.** -/
theorem integral_eq_integral_tile (D : TBData ι A) (t : ι) {φ : ℂ → ℂ} (hφ : Integrable φ) :
    ∫ y, φ y = ∫ q in D.tile t, ∑' n : ℤ × ℤ, φ (q + pt (D.a₁ t) (D.a₂ t) n) := by
  have h := integral_eq_integral_tsum_translates (D.latt t) (D.isAddFundamentalDomain_tile t)
    MeasurableSet.univ hφ.integrableOn
  rw [Measure.restrict_univ] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  beta_reduce
  rw [← (D.lattEquiv t).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [Set.indicator_univ, lattEquiv_coe]

/-! ### The periodic sum over the lattice -/

theorem summable_exp_lattice (D : TBData ι A) (t : ι) {γ : ℝ} (hγ : 0 < γ) :
    Summable fun n : ℤ × ℤ ↦ Real.exp (-(γ * ‖pt (D.a₁ t) (D.a₂ t) n‖)) :=
  summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le) fun s ↦
    discrete_sum_finset (fun n ↦ pt (D.a₁ t) (D.a₂ t) n) (sepConst_pos (D.hA t))
      (fun _ _ hij ↦ sepConst_le_norm_sub (D.hA t) hij) hγ s

theorem norm_translate_le {g : ℂ → ℂ} {C γ : ℝ} (hγ : 0 < γ)
    (hbound : ∀ x, ‖g x‖ ≤ C * Real.exp (-(γ * ‖x‖))) {r : ℝ} {u : ℂ} (hu : ‖u‖ ≤ r) (R : ℂ) :
    ‖g (u + R)‖ ≤ C * Real.exp (γ * r) * Real.exp (-(γ * ‖R‖)) := by
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hbound 0)
    simpa using h
  refine (hbound _).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
  have h1 : ‖R‖ ≤ ‖u + R‖ + ‖u‖ := by
    have h := norm_sub_le (u + R) u
    rwa [add_sub_cancel_left] at h
  have h2 := mul_le_mul_of_nonneg_left (show ‖R‖ ≤ ‖u + R‖ + r by linarith) hγ.le
  linarith

/-- The sum of `g` over the translates of `u` by the lattice `ℛ_t`. -/
noncomputable def per (D : TBData ι A) (t : ι) (g : ℂ → ℂ) (u : ℂ) : ℂ :=
  ∑' n : ℤ × ℤ, g (u + pt (D.a₁ t) (D.a₂ t) n)

theorem summable_translates (D : TBData ι A) (t : ι) {g : ℂ → ℂ} {C γ : ℝ} (hγ : 0 < γ)
    (hbound : ∀ x, ‖g x‖ ≤ C * Real.exp (-(γ * ‖x‖))) (u : ℂ) :
    Summable fun n : ℤ × ℤ ↦ g (u + pt (D.a₁ t) (D.a₂ t) n) :=
  Summable.of_norm_bounded ((D.summable_exp_lattice t hγ).mul_left (C * Real.exp (γ * ‖u‖)))
    fun _ ↦ norm_translate_le hγ hbound le_rfl _

theorem continuous_per (D : TBData ι A) (t : ι) {g : ℂ → ℂ} (hg : Continuous g) {C γ : ℝ}
    (hγ : 0 < γ) (hbound : ∀ x, ‖g x‖ ≤ C * Real.exp (-(γ * ‖x‖))) :
    Continuous (D.per t g) := by
  rw [continuous_iff_continuousAt]
  intro u
  have h := continuousOn_tsum (f := fun (n : ℤ × ℤ) (v : ℂ) ↦ g (v + pt (D.a₁ t) (D.a₂ t) n))
    (s := Metric.ball 0 (‖u‖ + 1))
    (u := fun n ↦ C * Real.exp (γ * (‖u‖ + 1)) * Real.exp (-(γ * ‖pt (D.a₁ t) (D.a₂ t) n‖)))
    (fun n ↦ (hg.comp (show Continuous fun v : ℂ ↦ v + pt (D.a₁ t) (D.a₂ t) n by
      fun_prop)).continuousOn)
    ((D.summable_exp_lattice t hγ).mul_left _)
    (fun n x hx ↦ norm_translate_le hγ hbound
      (by rw [Metric.mem_ball, dist_zero_right] at hx; exact hx.le) _)
  exact h.continuousAt (Metric.isOpen_ball.mem_nhds (by simp))

theorem per_add_pt (D : TBData ι A) (t : ι) (g : ℂ → ℂ) (u : ℂ) (k : ℤ × ℤ) :
    D.per t g (u + pt (D.a₁ t) (D.a₂ t) k) = D.per t g u := by
  unfold per
  rw [← (Equiv.addLeft k).tsum_eq (fun n ↦ g (u + pt (D.a₁ t) (D.a₂ t) n))]
  refine tsum_congr fun n ↦ ?_
  rw [Equiv.coe_addLeft, pt_add, add_assoc]

/-- The pairing of a reciprocal lattice vector with a point in lattice coordinates. -/
theorem dot_recip (D : TBData ι A) (t : ι) (m : ℤ × ℤ) (x y : ℝ) :
    dot (pt (D.b₁ t) (D.b₂ t) m) ((x : ℂ) * D.a₁ t + (y : ℂ) * D.a₂ t)
      = 2 * Real.pi * (m.1 * x + m.2 * y) := by
  rw [dot_pt_left, dot_add_right, dot_add_right, dot_real_mul_right, dot_real_mul_right,
    dot_real_mul_right, dot_real_mul_right, D.dual₁₁, D.dual₁₂, D.dual₂₁, D.dual₂₂]
  ring

theorem exp_neg_dot_lattice (D : TBData ι A) (t : ι) (m n : ℤ × ℤ) :
    exp (-(I * (dot (pt (D.b₁ t) (D.b₂ t) m) (pt (D.a₁ t) (D.a₂ t) n) : ℝ))) = 1 := by
  rw [Complex.exp_neg, D.exp_dot_lattice t m n, inv_one]

/-- The periodic sum of `g(y) e^{-iG·y}` for `G ∈ ℛ_t^*`. -/
theorem tsum_mul_char (D : TBData ι A) (t : ι) (g : ℂ → ℂ) (m : ℤ × ℤ) (q : ℂ) :
    ∑' n : ℤ × ℤ, g (q + pt (D.a₁ t) (D.a₂ t) n)
        * exp (-(I * (dot (pt (D.b₁ t) (D.b₂ t) m) (q + pt (D.a₁ t) (D.a₂ t) n) : ℝ)))
      = exp (-(I * (dot (pt (D.b₁ t) (D.b₂ t) m) q : ℝ))) * D.per t g q := by
  unfold per
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [dot_add_right, Complex.ofReal_add, mul_add, neg_add, Complex.exp_add,
    D.exp_neg_dot_lattice t m n, mul_one, mul_comm]

theorem integrable_exp_norm {γ : ℝ} (hγ : 0 < γ) :
    Integrable fun y : ℂ ↦ Real.exp (-(γ * ‖y‖)) := by
  refine (integral_radialTail hγ le_rfl).1.congr (ae_of_all _ fun y ↦ ?_)
  exact Set.indicator_of_mem (Set.mem_Ici.mpr (norm_nonneg y)) _

theorem continuous_dot_right (G : ℂ) : Continuous fun y : ℂ ↦ dot G y := by
  unfold dot
  fun_prop

theorem integrable_mul_char {g : ℂ → ℂ} (hg : Continuous g) {C γ : ℝ} (hγ : 0 < γ)
    (hbound : ∀ x, ‖g x‖ ≤ C * Real.exp (-(γ * ‖x‖))) (G : ℂ) :
    Integrable fun y : ℂ ↦ g y * exp (-(I * (dot G y : ℝ))) := by
  have hc : Continuous fun y : ℂ ↦ g y * exp (-(I * (dot G y : ℝ))) :=
    hg.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_dot_right G))).neg)
  refine ((integrable_exp_norm hγ).const_mul C).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, norm_exp_neg_I_mul, mul_one]
  exact hbound y

/-! ### The periodic sum as a continuous function on the torus -/

/-- The periodic sum in lattice coordinates. -/
noncomputable def perCoord (D : TBData ι A) (t : ι) (g : ℂ → ℂ) (x : Fin 2 → ℝ) : ℂ :=
  D.per t g ((x 0 : ℂ) * D.a₁ t + (x 1 : ℂ) * D.a₂ t)

theorem perCoord_add_int (D : TBData ι A) (t : ι) (g : ℂ → ℂ) (x : Fin 2 → ℝ) (k : Fin 2 → ℤ) :
    D.perCoord t g (fun i ↦ x i + (k i : ℝ)) = D.perCoord t g x := by
  have h : ((x 0 + (k 0 : ℝ) : ℝ) : ℂ) * D.a₁ t + ((x 1 + (k 1 : ℝ) : ℝ) : ℂ) * D.a₂ t
      = ((x 0 : ℂ) * D.a₁ t + (x 1 : ℂ) * D.a₂ t) + pt (D.a₁ t) (D.a₂ t) (k 0, k 1) := by
    simp only [pt]
    push_cast
    ring
  unfold perCoord
  rw [h, per_add_pt]

/-- The projection of the plane of lattice coordinates onto the torus. -/
def toTorus (x : Fin 2 → ℝ) : UnitAddTorus (Fin 2) := fun i ↦ (x i : UnitAddCircle)

theorem isOpenQuotientMap_toTorus : IsOpenQuotientMap toTorus :=
  IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk

/-- The periodic sum as a function on the torus. -/
noncomputable def perTorusFun (D : TBData ι A) (t : ι) (g : ℂ → ℂ) (z : UnitAddTorus (Fin 2)) :
    ℂ :=
  D.perCoord t g fun i ↦ ((AddCircle.equivIco (1 : ℝ) 0 (z i) : Set.Ico (0 : ℝ) (0 + 1)) : ℝ)

theorem perTorusFun_toTorus (D : TBData ι A) (t : ι) (g : ℂ → ℂ) (x : Fin 2 → ℝ) :
    D.perTorusFun t g (toTorus x) = D.perCoord t g x := by
  have h : (fun i ↦ ((AddCircle.equivIco (1 : ℝ) 0 (toTorus x i) : Set.Ico (0 : ℝ) (0 + 1)) : ℝ))
      = fun i ↦ x i + ((-⌊x i⌋ : ℤ) : ℝ) := by
    funext i
    rw [toTorus, AddCircle.coe_equivIco_mk_apply, div_one, mul_one, Int.fract]
    push_cast
    ring
  rw [perTorusFun, h, perCoord_add_int]

theorem continuous_perCoord (D : TBData ι A) (t : ι) {g : ℂ → ℂ} (hg : Continuous g) {C γ : ℝ}
    (hγ : 0 < γ) (hbound : ∀ x, ‖g x‖ ≤ C * Real.exp (-(γ * ‖x‖))) :
    Continuous (D.perCoord t g) :=
  (D.continuous_per t hg hγ hbound).comp
    (show Continuous fun x : Fin 2 → ℝ ↦ (x 0 : ℂ) * D.a₁ t + (x 1 : ℂ) * D.a₂ t by fun_prop)

/-- The periodic sum as a continuous function on the torus. -/
noncomputable def perTorus (D : TBData ι A) (t : ι) {g : ℂ → ℂ} (hg : Continuous g) {C γ : ℝ}
    (hγ : 0 < γ) (hbound : ∀ x, ‖g x‖ ≤ C * Real.exp (-(γ * ‖x‖))) :
    C(UnitAddTorus (Fin 2), ℂ) where
  toFun := D.perTorusFun t g
  continuous_toFun := by
    rw [← isOpenQuotientMap_toTorus.continuous_comp_iff]
    have h : D.perTorusFun t g ∘ toTorus = D.perCoord t g := funext (D.perTorusFun_toTorus t g)
    rw [h]
    exact D.continuous_perCoord t hg hγ hbound

/-- The characters of the torus in lattice coordinates. -/
theorem mFourier_toTorus (D : TBData ι A) (t : ι) (m : Fin 2 → ℤ) (x : Fin 2 → ℝ) :
    UnitAddTorus.mFourier m (toTorus x)
      = exp (I * (dot (pt (D.b₁ t) (D.b₂ t) (m 0, m 1))
          ((x 0 : ℂ) * D.a₁ t + (x 1 : ℂ) * D.a₂ t) : ℝ)) := by
  show ∏ i, fourier (m i) (toTorus x i) = _
  rw [Fin.prod_univ_two]
  show fourier (m 0) ((x 0 : ℝ) : UnitAddCircle) * fourier (m 1) ((x 1 : ℝ) : UnitAddCircle) = _
  rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add, dot_recip]
  congr 1
  push_cast
  ring

/-! ### The Fourier coefficients of the periodic sum -/

/-- The Fourier coefficients of the periodic sum: `|Γ_t|⁻¹ ∫ g(y) e^{-iG·y} dy`. -/
theorem mFourierCoeff_perTorus (D : TBData ι A) (t : ι) {g : ℂ → ℂ} (hg : Continuous g)
    {C γ : ℝ} (hγ : 0 < γ) (hbound : ∀ x, ‖g x‖ ≤ C * Real.exp (-(γ * ‖x‖))) (m : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (D.perTorus t hg hγ hbound) m
      = ((|(conj (D.a₁ t) * D.a₂ t).im|⁻¹ : ℝ) : ℂ)
        * ∫ y, g y * exp (-(I * (dot (pt (D.b₁ t) (D.b₂ t) (m 0, m 1)) y : ℝ))) := by
  have hdet : 0 < |(conj (D.a₁ t) * D.a₂ t).im| := abs_pos.mpr (D.hA t)
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ m 0]
  have hset : {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin 2 → ℝ) i) ((0 : Fin 2 → ℝ) i + 1)}
      = MeasurableEquiv.finTwoArrow ⁻¹' (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) := by
    ext x
    simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, Pi.zero_apply, zero_add, Set.mem_preimage,
      Set.mem_prod]
    rfl
  have hint : ∀ x : Fin 2 → ℝ,
      UnitAddTorus.mFourier (-m) (fun i ↦ ((x i : ℝ) : UnitAddCircle))
          • (D.perTorus t hg hγ hbound) (fun i ↦ ((x i : ℝ) : UnitAddCircle))
        = (fun p : ℝ × ℝ ↦ (fun q : ℂ ↦ exp (-(I * (dot (pt (D.b₁ t) (D.b₂ t) (m 0, m 1)) q : ℝ)))
            * D.per t g q) ((p.1 : ℂ) * D.a₁ t + (p.2 : ℂ) * D.a₂ t))
          (MeasurableEquiv.finTwoArrow x) := by
    intro x
    have h1 := D.mFourier_toTorus t (-m) x
    have h2 := D.perTorusFun_toTorus t g x
    have h3 : exp (I * (dot (pt (D.b₁ t) (D.b₂ t) ((-m) 0, (-m) 1))
          ((x 0 : ℂ) * D.a₁ t + (x 1 : ℂ) * D.a₂ t) : ℝ))
        = exp (-(I * (dot (pt (D.b₁ t) (D.b₂ t) (m 0, m 1))
          ((x 0 : ℂ) * D.a₁ t + (x 1 : ℂ) * D.a₂ t) : ℝ))) := by
      rw [dot_recip, dot_recip]
      congr 1
      simp only [Pi.neg_apply]
      push_cast
      ring
    rw [h3] at h1
    show UnitAddTorus.mFourier (-m) (toTorus x) * D.perTorusFun t g (toTorus x) = _
    rw [h1, h2]
    rfl
  rw [hset, setIntegral_congr_fun (MeasurableEquiv.finTwoArrow.measurable
    (measurableSet_Ioc.prod measurableSet_Ioc)) (fun x _ ↦ hint x)]
  have h0 := (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding
    (fun p : ℝ × ℝ ↦ (fun q : ℂ ↦ exp (-(I * (dot (pt (D.b₁ t) (D.b₂ t) (m 0, m 1)) q : ℝ)))
      * D.per t g q) ((p.1 : ℂ) * D.a₁ t + (p.2 : ℂ) * D.a₂ t))
    (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1)
  rw [h0]
  have h1 := integral_image_cellMap (D.hA t)
    (measurableSet_Ioc.prod measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1))
    (fun q : ℂ ↦ exp (-(I * (dot (pt (D.b₁ t) (D.b₂ t) (m 0, m 1)) q : ℝ))) * D.per t g q)
  have h2 := D.integral_eq_integral_tile t
    (integrable_mul_char hg hγ hbound (pt (D.b₁ t) (D.b₂ t) (m 0, m 1)))
  simp_rw [D.tsum_mul_char t g (m 0, m 1)] at h2
  rw [h2]
  unfold tile
  rw [h1, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hdet.ne',
    Complex.ofReal_one, one_mul]

/-- **The Poisson summation formula on the lattice `ℛ_t`**: for a continuous function `g` with
`|g(x)| ≤ C e^{-γ‖x‖}` whose transform is absolutely summable over the reciprocal lattice,

  `∑_{R ∈ ℛ_t} g(u + R) = |Γ_t|⁻¹ ∑_{G ∈ ℛ_t^*} (∫ g(y) e^{-iG·y} dy) e^{iG·u}`,

with `|Γ_t| = |a₁ ∧ a₂|` the area of the unit cell. -/
theorem poisson (D : TBData ι A) (t : ι) {g : ℂ → ℂ} (hg : Continuous g) {C γ : ℝ}
    (hγ : 0 < γ) (hbound : ∀ x, ‖g x‖ ≤ C * Real.exp (-(γ * ‖x‖)))
    (hsum : Summable fun m : ℤ × ℤ ↦
      ‖∫ y, g y * exp (-(I * (dot (pt (D.b₁ t) (D.b₂ t) m) y : ℝ)))‖) (u : ℂ) :
    HasSum (fun m : ℤ × ℤ ↦ ((|(conj (D.a₁ t) * D.a₂ t).im|⁻¹ : ℝ) : ℂ)
        * (∫ y, g y * exp (-(I * (dot (pt (D.b₁ t) (D.b₂ t) m) y : ℝ))))
        * exp (I * (dot (pt (D.b₁ t) (D.b₂ t) m) u : ℝ)))
      (∑' n : ℤ × ℤ, g (u + pt (D.a₁ t) (D.a₂ t) n)) := by
  have hco := D.mFourierCoeff_perTorus t hg hγ hbound
  have hS : Summable (UnitAddTorus.mFourierCoeff (D.perTorus t hg hγ hbound)) := by
    refine Summable.of_norm ?_
    have h1 := (hsum.comp_injective (finTwoArrowEquiv ℤ).injective).mul_left
      ‖((|(conj (D.a₁ t) * D.a₂ t).im|⁻¹ : ℝ) : ℂ)‖
    refine h1.congr fun m ↦ ?_
    rw [hco, norm_mul]
    rfl
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hS
    (toTorus ![D.co₁ t u, D.co₂ t u])
  have hu : ((![D.co₁ t u, D.co₂ t u] 0 : ℝ) : ℂ) * D.a₁ t
      + ((![D.co₁ t u, D.co₂ t u] 1 : ℝ) : ℂ) * D.a₂ t = u := (D.expand t u).symm
  have hval : (D.perTorus t hg hγ hbound) (toTorus ![D.co₁ t u, D.co₂ t u])
      = ∑' n : ℤ × ℤ, g (u + pt (D.a₁ t) (D.a₂ t) n) := by
    show D.perTorusFun t g (toTorus ![D.co₁ t u, D.co₂ t u]) = _
    rw [perTorusFun_toTorus, perCoord, hu, per]
  rw [hval] at h
  rw [← (finTwoArrowEquiv ℤ).hasSum_iff]
  convert h using 1
  funext m
  rw [hco, D.mFourier_toTorus t m, hu, smul_eq_mul]
  rfl

end TBData

end DosProofs
