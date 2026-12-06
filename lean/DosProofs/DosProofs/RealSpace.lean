import DosProofs.Poisson2D
set_option linter.deprecated false

/-!
# The real space Hamiltonian `H` of the trilayer

The sites are `Ω = {(R, jα)}`, here `ι × (ℤ × ℤ) × A` with the position
`pos (j, n, α) = n₁ a₁ + n₂ a₂ + τ_{jα}`. The matrix of `H` (Section 2.1 of the manuscript) is

  `[H]_{(R,jα),(R',kβ)} = (h_{jβ}^{jα})_{R-R'}` if `j = k`, and
  `[H]_{(R,jα),(R',kβ)} = h_{kβ}^{jα}(R + τ_{jα} - R' - τ_{kβ})` if `j ≠ k`,

with the intralayer coefficients `D.hin` and continuous interlayer hopping functions
`h_{kβ}^{jα}` (`RealData.hre`) with `|h(x)| ≤ C e^{-γ‖x‖}` whose Fourier transforms
`(4π²)⁻¹ ∫ h(x) e^{-iξ·x} dx` are the functions `D.hhat` of the reciprocal Hamiltonian
(Assumption 2.4).

* `realEntry`, `realSchur`: the absolute row and column sums are bounded.
* `Hreal b`: the bounded self-adjoint operator `H` in a Hilbert basis indexed by the sites.
-/

set_option linter.unusedSectionVars false

namespace DosProofs

open Complex ComplexConjugate MeasureTheory Filter Topology Finset

/-- The sites `(R, jα)` of the trilayer: layer, lattice coordinates, orbital. -/
abbrev Site (ι A : Type*) := ι × (ℤ × ℤ) × A

namespace TBData

variable {ι A : Type*}

/-- The interlayer hopping functions in real space, with the decay of Assumption 2.4 and the
continuous Fourier transform `ĥ = (4π²)⁻¹ ∫ h(x) e^{-iξ·x} dx` given by `D.hhat`. -/
structure RealData (D : TBData ι A) where
  /-- `h_{kβ}^{jα}`, with the arguments `j α k β` -/
  hre : ι → A → ι → A → ℂ → ℂ
  Cr : ℝ
  γr : ℝ
  Cr_nonneg : 0 ≤ Cr
  γr_pos : 0 < γr
  cont : ∀ j α k β, Continuous (hre j α k β)
  le : ∀ j α k β x, ‖hre j α k β x‖ ≤ Cr * Real.exp (-(γr * ‖x‖))
  ft : ∀ j α k β ξ, D.hhat j α k β ξ
    = (1 / (4 * (Real.pi : ℂ) ^ 2)) * ∫ x, hre j α k β x * exp (-(I * (dot ξ x : ℝ)))
  herm : ∀ j α k β x, hre k β j α x = conj (hre j α k β (-x))

/-- The position `R + τ_{jα}` of a site. -/
noncomputable def pos (D : TBData ι A) (x : Site ι A) : ℂ :=
  pt (D.a₁ x.1) (D.a₂ x.1) x.2.1 + D.τ x.1 x.2.2

variable [DecidableEq ι]

/-- The matrix of the real space Hamiltonian `H`. -/
noncomputable def realEntry (D : TBData ι A) (R : D.RealData) (x y : Site ι A) : ℂ :=
  if x.1 = y.1 then D.hin x.1 x.2.2 y.2.2 (x.2.1 - y.2.1)
  else R.hre x.1 x.2.2 y.1 y.2.2 (D.pos x - D.pos y)

theorem realEntry_herm (D : TBData ι A) (R : D.RealData) (x y : Site ι A) :
    D.realEntry R y x = conj (D.realEntry R x y) := by
  unfold realEntry
  by_cases h : x.1 = y.1
  · rw [if_pos h.symm, if_pos h, D.hin_herm,
      neg_sub, h]
  · rw [if_neg (Ne.symm h), if_neg h, R.herm,
      neg_sub]

variable [Fintype ι] [Fintype A]

/-- The lattice sum constant of layer `t` for the decay rate `γ`. -/
noncomputable def latK (D : TBData ι A) (γ : ℝ) (t : ι) : ℝ := sumK γ (sepConst (D.a₁ t) (D.a₂ t))

/-- The bound of the absolute row and column sums of `H`. -/
noncomputable def CR (D : TBData ι A) (R : D.RealData) : ℝ :=
  Fintype.card A * ∑ t, (D.Cin * D.latK D.γ₁ t + R.Cr * D.latK R.γr t)

theorem latK_nonneg (D : TBData ι A) (γ : ℝ) (t : ι) : 0 ≤ D.latK γ t := sumK_nonneg _ _

theorem CR_nonneg (D : TBData ι A) (R : D.RealData) : 0 ≤ D.CR R := by
  unfold CR
  have := D.Cin_nonneg; have := R.Cr_nonneg
  have : ∀ t, 0 ≤ D.Cin * D.latK D.γ₁ t + R.Cr * D.latK R.γr t := fun t ↦ by
    have := D.latK_nonneg D.γ₁ t; have := D.latK_nonneg R.γr t; positivity
  have := Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) ↦ this t
  positivity

/-- A sum over finitely many sites is at most the sum over all layers and orbitals and the
lattice coordinates that occur. -/
theorem sum_sites_le (s : Finset (Site ι A)) (f : Site ι A → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s, f x ≤ ∑ k, ∑ β, ∑ n ∈ s.image (fun x ↦ x.2.1), f (k, n, β) := by
  classical
  have hsub : s ⊆ (Finset.univ ×ˢ (s.image fun x ↦ x.2.1) ×ˢ Finset.univ) := by
    intro x hx
    simp only [Finset.mem_product, Finset.mem_univ, true_and, and_true, Finset.mem_image]
    exact ⟨x, hx, rfl⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ hf x).trans (le_of_eq ?_)
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_product, Finset.sum_comm]

theorem sum_hin_le (D : TBData ι A) (t : ι) (α β : A) (n : ℤ × ℤ) (T : Finset (ℤ × ℤ)) :
    ∑ m ∈ T, ‖D.hin t α β (n - m)‖ ≤ D.Cin * D.latK D.γ₁ t := by
  refine (Finset.sum_le_sum fun m _ ↦ D.hin_le t α β (n - m)).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ D.Cin_nonneg
  refine discrete_sum_finset (fun m ↦ pt (D.a₁ t) (D.a₂ t) (n - m)) (sepConst_pos (D.hA t))
    (fun i j hij ↦ ?_) D.γ₁_pos T
  rw [← pt_sub, show n - i - (n - j) = j - i by abel]
  exact sepConst_le_norm_pt (D.hA t) (sub_ne_zero.mpr (Ne.symm hij))

theorem sum_hin_le' (D : TBData ι A) (t : ι) (α β : A) (n : ℤ × ℤ) (T : Finset (ℤ × ℤ)) :
    ∑ m ∈ T, ‖D.hin t α β (m - n)‖ ≤ D.Cin * D.latK D.γ₁ t := by
  refine (Finset.sum_le_sum fun m _ ↦ D.hin_le t α β (m - n)).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ D.Cin_nonneg
  refine discrete_sum_finset (fun m ↦ pt (D.a₁ t) (D.a₂ t) (m - n)) (sepConst_pos (D.hA t))
    (fun i j hij ↦ ?_) D.γ₁_pos T
  rw [← pt_sub]
  have : i - n - (j - n) = i - j := by abel
  rw [this]
  exact sepConst_le_norm_pt (D.hA t) (sub_ne_zero.mpr hij)

theorem sum_decay_le (D : TBData ι A) (t : ι) {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ)
    (f : ℂ → ℂ) (hf : ∀ x, ‖f x‖ ≤ C * Real.exp (-(γ * ‖x‖))) (u : ℂ) (T : Finset (ℤ × ℤ)) :
    ∑ m ∈ T, ‖f (u - pt (D.a₁ t) (D.a₂ t) m)‖ ≤ C * D.latK γ t := by
  refine (Finset.sum_le_sum fun m _ ↦ hf _).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hC
  refine discrete_sum_finset (fun m ↦ u - pt (D.a₁ t) (D.a₂ t) m) (sepConst_pos (D.hA t))
    (fun i j hij ↦ ?_) hγ T
  have : u - pt (D.a₁ t) (D.a₂ t) i - (u - pt (D.a₁ t) (D.a₂ t) j)
      = pt (D.a₁ t) (D.a₂ t) j - pt (D.a₁ t) (D.a₂ t) i := by ring
  rw [this]
  exact sepConst_le_norm_sub (D.hA t) (Ne.symm hij)

theorem sum_decay_le' (D : TBData ι A) (t : ι) {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ)
    (f : ℂ → ℂ) (hf : ∀ x, ‖f x‖ ≤ C * Real.exp (-(γ * ‖x‖))) (u : ℂ) (T : Finset (ℤ × ℤ)) :
    ∑ m ∈ T, ‖f (pt (D.a₁ t) (D.a₂ t) m - u)‖ ≤ C * D.latK γ t := by
  have h := D.sum_decay_le t hC hγ (fun x ↦ f (-x)) (fun x ↦ by have h' := hf (-x); rwa [norm_neg] at h') u T
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ ↦ ?_)) h
  rw [neg_sub]

theorem pos_sub_eq (D : TBData ι A) (x : Site ι A) (k : ι) (n : ℤ × ℤ) (β : A) :
    D.pos x - D.pos (k, n, β) = (D.pos x - D.τ k β) - pt (D.a₁ k) (D.a₂ k) n := by
  unfold pos; ring

theorem pos_sub_eq' (D : TBData ι A) (y : Site ι A) (k : ι) (n : ℤ × ℤ) (α : A) :
    D.pos (k, n, α) - D.pos y = pt (D.a₁ k) (D.a₂ k) n - (D.pos y - D.τ k α) := by
  unfold pos; ring

theorem term_nonneg (D : TBData ι A) (R : D.RealData) (k : ι) :
    0 ≤ D.Cin * D.latK D.γ₁ k + R.Cr * D.latK R.γr k := by
  have := D.Cin_nonneg; have := R.Cr_nonneg
  have := D.latK_nonneg D.γ₁ k; have := D.latK_nonneg R.γr k
  positivity

theorem sum_sum_le_CR (D : TBData ι A) (R : D.RealData) (F : ι → A → ℝ)
    (hF : ∀ k β, F k β ≤ D.Cin * D.latK D.γ₁ k + R.Cr * D.latK R.γr k) :
    ∑ k, ∑ β, F k β ≤ D.CR R := by
  unfold CR
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  refine (Finset.sum_le_sum fun β _ ↦ hF k β).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem realEntry_row_le (D : TBData ι A) (R : D.RealData) (x : Site ι A)
    (s : Finset (Site ι A)) : ∑ y ∈ s, ‖D.realEntry R x y‖ ≤ D.CR R := by
  refine (sum_sites_le s _ fun _ ↦ norm_nonneg _).trans (D.sum_sum_le_CR R _ fun k β ↦ ?_)
  have h1 := D.latK_nonneg D.γ₁ k; have h2 := D.latK_nonneg R.γr k
  have := D.Cin_nonneg; have := R.Cr_nonneg
  by_cases hk : x.1 = k
  · have e : ∀ n, D.realEntry R x (k, n, β) = D.hin k x.2.2 β (x.2.1 - n) := fun n ↦ by
      unfold realEntry; rw [if_pos hk, hk]
    simp_rw [e]
    have := D.sum_hin_le k x.2.2 β x.2.1 (s.image fun x ↦ x.2.1)
    nlinarith
  · have e : ∀ n, D.realEntry R x (k, n, β)
        = R.hre x.1 x.2.2 k β ((D.pos x - D.τ k β) - pt (D.a₁ k) (D.a₂ k) n) := fun n ↦ by
      unfold realEntry; rw [if_neg hk, pos_sub_eq]
    simp_rw [e]
    have := D.sum_decay_le k R.Cr_nonneg R.γr_pos _ (R.le x.1 x.2.2 k β) (D.pos x - D.τ k β)
      (s.image fun x ↦ x.2.1)
    nlinarith

theorem realEntry_col_le (D : TBData ι A) (R : D.RealData) (y : Site ι A)
    (s : Finset (Site ι A)) : ∑ x ∈ s, ‖D.realEntry R x y‖ ≤ D.CR R := by
  refine (sum_sites_le s _ fun _ ↦ norm_nonneg _).trans (D.sum_sum_le_CR R _ fun k α ↦ ?_)
  have h1 := D.latK_nonneg D.γ₁ k; have h2 := D.latK_nonneg R.γr k
  have := D.Cin_nonneg; have := R.Cr_nonneg
  by_cases hk : k = y.1
  · have e : ∀ n, D.realEntry R (k, n, α) y = D.hin k α y.2.2 (n - y.2.1) := fun n ↦ by
      unfold realEntry; rw [if_pos hk]
    simp_rw [e]
    have := D.sum_hin_le' k α y.2.2 y.2.1 (s.image fun x ↦ x.2.1)
    nlinarith
  · have e : ∀ n, D.realEntry R (k, n, α) y
        = R.hre k α y.1 y.2.2 (pt (D.a₁ k) (D.a₂ k) n - (D.pos y - D.τ k α)) := fun n ↦ by
      unfold realEntry; rw [if_neg hk, pos_sub_eq']
    simp_rw [e]
    have := D.sum_decay_le' k R.Cr_nonneg R.γr_pos _ (R.le k α y.1 y.2.2) (D.pos y - D.τ k α)
      (s.image fun x ↦ x.2.1)
    nlinarith

theorem realSchur (D : TBData ι A) (R : D.RealData) : SchurBound (D.realEntry R) (D.CR R) :=
  ⟨D.realEntry_row_le R, D.realEntry_col_le R⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The real space Hamiltonian `H`** in a Hilbert basis indexed by the sites. -/
noncomputable def Hreal (D : TBData ι A) (R : D.RealData) (b : HilbertBasis (Site ι A) ℂ H) :
    H →L[ℂ] H :=
  opOfEntries b (D.realEntry R)

omit [CompleteSpace H] in
theorem Hreal_entry (D : TBData ι A) (R : D.RealData) (b : HilbertBasis (Site ι A) ℂ H)
    (x y : Site ι A) : inner ℂ (b x) (D.Hreal R b (b y)) = D.realEntry R x y :=
  opOfEntries_entry b (D.CR_nonneg R) (D.realSchur R) x y

omit [CompleteSpace H] in
theorem norm_Hreal_le (D : TBData ι A) (R : D.RealData) (b : HilbertBasis (Site ι A) ℂ H) :
    ‖D.Hreal R b‖ ≤ D.CR R :=
  norm_opOfEntries_le b (D.CR_nonneg R) (D.realSchur R)

theorem isSelfAdjoint_Hreal (D : TBData ι A) (R : D.RealData)
    (b : HilbertBasis (Site ι A) ℂ H) : IsSelfAdjoint (D.Hreal R b) :=
  isSelfAdjoint_opOfEntries b (D.CR_nonneg R) (D.realSchur R) fun x y ↦ D.realEntry_herm R x y

/-! ### Sums over the sites and the Bloch transform -/

omit [DecidableEq ι] in
theorem summable_slice {ψ : Site ι A → ℂ} (hψ : Summable fun x ↦ ‖ψ x‖) (k : ι) (β : A) :
    Summable fun n : ℤ × ℤ ↦ ‖ψ (k, n, β)‖ :=
  hψ.comp_injective (i := fun n : ℤ × ℤ ↦ ((k, n, β) : Site ι A)) fun n n' h ↦ by
    simpa using h

omit [DecidableEq ι] in
/-- A sum over the sites is the sum over the layers, the orbitals and the lattice. -/
theorem tsum_site {f : Site ι A → ℂ} (hf : Summable fun x ↦ ‖f x‖) :
    ∑' x, f x = ∑ k, ∑ β, ∑' n : ℤ × ℤ, f (k, n, β) := by
  have hs : Summable f := hf.of_norm
  rw [hs.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : Summable fun c : (ℤ × ℤ) × A ↦ f (k, c) :=
    (hf.comp_injective (i := fun c : (ℤ × ℤ) × A ↦ ((k, c) : Site ι A))
      fun c c' h ↦ by simpa using h).of_norm
  rw [hk.tsum_prod]
  rw [← Summable.tsum_finsetSum (s := Finset.univ) fun β _ ↦ (summable_slice hf k β).of_norm]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype]

/-- The layer Bloch transform `∑_R e^{-ip·(R + τ_{kβ})} ψ_{(R,kβ)}` (without the factor
`1/c_k^*` of Definition 2.8). -/
noncomputable def bloch (D : TBData ι A) (ψ : Site ι A → ℂ) (k : ι) (β : A) (p : ℂ) : ℂ :=
  ∑' n : ℤ × ℤ, exp (-(I * (dot p (D.pos (k, n, β)) : ℝ))) * ψ (k, n, β)

theorem summable_bloch_term (D : TBData ι A) {ψ : Site ι A → ℂ}
    (hψ : Summable fun x ↦ ‖ψ x‖) (k : ι) (β : A) (p : ℂ) :
    Summable fun n : ℤ × ℤ ↦ ‖exp (-(I * (dot p (D.pos (k, n, β)) : ℝ))) * ψ (k, n, β)‖ := by
  refine (summable_slice hψ k β).congr fun n ↦ ?_
  rw [norm_mul, norm_exp_neg_I_mul, one_mul]

theorem norm_bloch_le (D : TBData ι A) {ψ : Site ι A → ℂ} (hψ : Summable fun x ↦ ‖ψ x‖)
    (k : ι) (β : A) (p : ℂ) : ‖D.bloch ψ k β p‖ ≤ ∑' x, ‖ψ x‖ := by
  refine (norm_tsum_le_tsum_norm (D.summable_bloch_term hψ k β p)).trans ?_
  have : (fun n : ℤ × ℤ ↦ ‖exp (-(I * (dot p (D.pos (k, n, β)) : ℝ))) * ψ (k, n, β)‖)
      = fun n ↦ ‖ψ (k, n, β)‖ := funext fun n ↦ by rw [norm_mul, norm_exp_neg_I_mul, one_mul]
  rw [this]
  exact (summable_slice hψ k β).tsum_le_tsum_of_inj (fun n : ℤ × ℤ ↦ ((k, n, β) : Site ι A))
    (fun n n' h ↦ by simpa using h) (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) hψ

theorem exp_neg_dot_add (p u v : ℂ) :
    exp (-(I * (dot p (u + v) : ℝ))) = exp (-(I * (dot p u : ℝ))) * exp (-(I * (dot p v : ℝ))) := by
  rw [dot_add_right, Complex.ofReal_add, mul_add, neg_add, Complex.exp_add]

/-- The intralayer block of the intertwining relation. -/
theorem tsum_intra (D : TBData ι A) (j : ι) (α β : A) (n' : ℤ × ℤ) (p : ℂ) :
    ∑' n : ℤ × ℤ, exp (-(I * (dot p (D.pos (j, n, α)) : ℝ))) * D.hin j α β (n - n')
      = exp (-(I * (dot p (D.pos (j, n', β)) : ℝ))) * D.intra j α β p := by
  unfold intra
  rw [← tsum_mul_left, ← (Equiv.addRight n').tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have : D.pos (j, m + n', α)
      = D.pos (j, n', β) + (pt (D.a₁ j) (D.a₂ j) m + (D.τ j α - D.τ j β)) := by
    unfold pos; rw [pt_add]; ring
  rw [this, exp_neg_dot_add]
  ring

/-- The area `|Γ_j^*|` of the reciprocal unit cell. -/
noncomputable def recipVol (D : TBData ι A) (j : ι) : ℝ := |(conj (D.b₁ j) * D.b₂ j).im|

theorem inv_vol_mul (D : TBData ι A) (j : ι) :
    |(conj (D.a₁ j) * D.a₂ j).im|⁻¹ * (4 * Real.pi ^ 2) = D.recipVol j := by
  have ha : 0 < |(conj (D.a₁ j) * D.a₂ j).im| := abs_pos.mpr (D.hA j)
  have h2 : |(conj (D.a₁ j) * D.a₂ j).im| * D.recipVol j = 4 * Real.pi ^ 2 := by
    unfold recipVol
    rw [← abs_mul, D.det_mul j, abs_of_nonneg (by positivity)]
  rw [← h2, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

theorem recipVol_nonneg (D : TBData ι A) (j : ι) : 0 ≤ D.recipVol j := abs_nonneg _

/-- The lattice sums `∑_m e^{-γ‖p + G_m‖}` over the reciprocal lattice are finite. -/
theorem summable_exp_recip (D : TBData ι A) (j : ι) {γ : ℝ} (hγ : 0 < γ) (p : ℂ) :
    Summable fun m : ℤ × ℤ ↦ Real.exp (-(γ * ‖p + pt (D.b₁ j) (D.b₂ j) m‖)) :=
  summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le) fun s ↦
    discrete_sum_finset (fun m ↦ p + pt (D.b₁ j) (D.b₂ j) m) (sepConst_pos (D.hB j))
      (fun a b hab ↦ by
        rw [show p + pt (D.b₁ j) (D.b₂ j) a - (p + pt (D.b₁ j) (D.b₂ j) b)
          = pt (D.b₁ j) (D.b₂ j) a - pt (D.b₁ j) (D.b₂ j) b by ring]
        exact sepConst_le_norm_sub (D.hB j) hab) hγ s

theorem integral_hre_char (D : TBData ι A) (R : D.RealData) (j k : ι) (α β : A) (p z G : ℂ) :
    ∫ y, (exp (-(I * (dot p y : ℝ))) * R.hre j α k β (y - z)) * exp (-(I * (dot G y : ℝ)))
      = exp (-(I * (dot (p + G) z : ℝ))) * (4 * (Real.pi : ℂ) ^ 2 * D.hhat j α k β (p + G)) := by
  rw [← integral_add_right_eq_self _ z]
  have e : ∀ x : ℂ, (exp (-(I * (dot p (x + z) : ℝ))) * R.hre j α k β (x + z - z))
        * exp (-(I * (dot G (x + z) : ℝ)))
      = exp (-(I * (dot (p + G) z : ℝ)))
        * (R.hre j α k β x * exp (-(I * (dot (p + G) x : ℝ)))) := fun x ↦ by
    rw [add_sub_cancel_right, ← mul_assoc, mul_comm _ (R.hre j α k β x)]
    rw [mul_assoc, ← Complex.exp_add, mul_comm (exp _), mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [dot_add_left, dot_add_right]
    push_cast
    ring
  simp_rw [e]
  rw [integral_const_mul, R.ft]
  have hπ : (4 * (Real.pi : ℂ) ^ 2) ≠ 0 := by
    have := Real.pi_pos
    exact_mod_cast (by positivity : (4 * Real.pi ^ 2 : ℝ) ≠ 0)
  field_simp

theorem norm_hre_shift_le (D : TBData ι A) (R : D.RealData) (j k : ι) (α β : A) (p z : ℂ) (y : ℂ) :
    ‖exp (-(I * (dot p y : ℝ))) * R.hre j α k β (y - z)‖
      ≤ R.Cr * Real.exp (R.γr * ‖z‖) * Real.exp (-(R.γr * ‖y‖)) := by
  rw [norm_mul, norm_exp_neg_I_mul, one_mul]
  refine (R.le j α k β (y - z)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) R.Cr_nonneg
  have h1 : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by
    have := norm_add_le (y - z) z; rwa [sub_add_cancel] at this
  have := R.γr_pos
  nlinarith

/-- **The interlayer block of the intertwining relation (Poisson summation).** -/
theorem hasSum_inter (D : TBData ι A) (R : D.RealData) (j k : ι) (α β : A) (z p : ℂ) :
    HasSum (fun m : ℤ × ℤ ↦ (D.recipVol j : ℂ)
        * exp (I * (dot (pt (D.b₁ j) (D.b₂ j) m) (D.τ j α) : ℝ))
        * D.hhat j α k β (p + pt (D.b₁ j) (D.b₂ j) m)
        * exp (-(I * (dot (p + pt (D.b₁ j) (D.b₂ j) m) z : ℝ))))
      (∑' n : ℤ × ℤ, exp (-(I * (dot p (D.pos (j, n, α)) : ℝ)))
        * R.hre j α k β (D.pos (j, n, α) - z)) := by
  set g : ℂ → ℂ := fun y ↦ exp (-(I * (dot p y : ℝ))) * R.hre j α k β (y - z) with hg
  have hgc : Continuous g := by
    refine (Complex.continuous_exp.comp ?_).mul ((R.cont j α k β).comp (by fun_prop))
    exact (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_dot_right p))).neg
  have hgb : ∀ y, ‖g y‖ ≤ (R.Cr * Real.exp (R.γr * ‖z‖)) * Real.exp (-(R.γr * ‖y‖)) :=
    fun y ↦ D.norm_hre_shift_le R j k α β p z y
  have hint : ∀ m : ℤ × ℤ, ∫ y, g y * exp (-(I * (dot (pt (D.b₁ j) (D.b₂ j) m) y : ℝ)))
      = exp (-(I * (dot (p + pt (D.b₁ j) (D.b₂ j) m) z : ℝ)))
        * (4 * (Real.pi : ℂ) ^ 2 * D.hhat j α k β (p + pt (D.b₁ j) (D.b₂ j) m)) :=
    fun m ↦ D.integral_hre_char R j k α β p z _
  have hsum : Summable fun m : ℤ × ℤ ↦
      ‖∫ y, g y * exp (-(I * (dot (pt (D.b₁ j) (D.b₂ j) m) y : ℝ)))‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((D.summable_exp_recip j D.γ₂_pos p).mul_left (4 * Real.pi ^ 2 * D.Cout))
    rw [hint, norm_mul, norm_exp_neg_I_mul, one_mul, norm_mul]
    have h4 : ‖(4 * (Real.pi : ℂ) ^ 2)‖ = 4 * Real.pi ^ 2 := by
      have : (4 * (Real.pi : ℂ) ^ 2) = ((4 * Real.pi ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h4, mul_assoc (4 * Real.pi ^ 2) D.Cout]
    exact mul_le_mul_of_nonneg_left (D.hhat_le j α k β _) (by positivity)
  have hP := D.poisson j hgc R.γr_pos hgb hsum (D.τ j α)
  have hlhs : ∑' n : ℤ × ℤ, g (D.τ j α + pt (D.a₁ j) (D.a₂ j) n)
      = ∑' n : ℤ × ℤ, exp (-(I * (dot p (D.pos (j, n, α)) : ℝ)))
        * R.hre j α k β (D.pos (j, n, α) - z) := by
    refine tsum_congr fun n ↦ ?_
    simp only [hg, pos, add_comm (D.τ j α)]
  rw [hlhs] at hP
  refine hP.congr_fun fun m ↦ ?_
  rw [hint, ← D.inv_vol_mul j]
  push_cast
  ring

/-! ### The intertwining relation (Proposition 2.1) -/

/-- The action of the matrix of `H` on a vector. -/
noncomputable def Hmat (D : TBData ι A) (R : D.RealData) (ψ : Site ι A → ℂ) (x : Site ι A) : ℂ :=
  ∑' y, D.realEntry R x y * ψ y

/-- The coefficients of the interlayer part of the momentum space Hamiltonian (2.33). -/
noncomputable def cterm (D : TBData ι A) (j : ι) (α : A) (k : ι) (β : A) (p : ℂ) (m : ℤ × ℤ) : ℂ :=
  (D.recipVol j : ℂ) * exp (I * (dot (pt (D.b₁ j) (D.b₂ j) m) (D.τ j α) : ℝ))
    * D.hhat j α k β (p + pt (D.b₁ j) (D.b₂ j) m)

theorem norm_cterm_le (D : TBData ι A) (j : ι) (α : A) (k : ι) (β : A) (p : ℂ) (m : ℤ × ℤ) :
    ‖D.cterm j α k β p m‖
      ≤ D.recipVol j * D.Cout * Real.exp (-(D.γ₂ * ‖p + pt (D.b₁ j) (D.b₂ j) m‖)) := by
  unfold cterm
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.recipVol_nonneg j),
    norm_exp_I_mul, mul_one, mul_assoc]
  exact mul_le_mul_of_nonneg_left (D.hhat_le j α k β _) (D.recipVol_nonneg j)

theorem summable_norm_cterm (D : TBData ι A) (j : ι) (α : A) (k : ι) (β : A) (p : ℂ) :
    Summable fun m ↦ ‖D.cterm j α k β p m‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (D.norm_cterm_le j α k β p)
    ((D.summable_exp_recip j D.γ₂_pos p).mul_left _)

theorem col_tsum_le (D : TBData ι A) (R : D.RealData) (j : ι) (α : A) (y : Site ι A) :
    Summable (fun n : ℤ × ℤ ↦ ‖D.realEntry R (j, n, α) y‖)
      ∧ ∑' n : ℤ × ℤ, ‖D.realEntry R (j, n, α) y‖ ≤ D.CR R := by
  classical
  have hT : ∀ T : Finset (ℤ × ℤ), ∑ n ∈ T, ‖D.realEntry R (j, n, α) y‖ ≤ D.CR R := fun T ↦ by
    have h := D.realEntry_col_le R y (T.image fun n ↦ ((j, n, α) : Site ι A))
    rwa [Finset.sum_image fun n _ n' _ h ↦ by simpa using h] at h
  have hs := summable_of_sum_le (fun _ ↦ norm_nonneg _) hT
  exact ⟨hs, hs.tsum_le_of_sum_le hT⟩

theorem row_summable (D : TBData ι A) (R : D.RealData) (x : Site ι A) :
    Summable fun y ↦ ‖D.realEntry R x y‖ :=
  (D.realSchur R).summable_row x

theorem norm_Hmat_le (D : TBData ι A) (R : D.RealData) {ψ : Site ι A → ℂ}
    (hψ : Summable fun x ↦ ‖ψ x‖) (x : Site ι A) :
    Summable (fun y ↦ ‖D.realEntry R x y * ψ y‖) := by
  have hb : ∀ y, ‖ψ y‖ ≤ ∑' z, ‖ψ z‖ := fun y ↦ hψ.le_tsum y fun _ _ ↦ norm_nonneg _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
    ((D.row_summable R x).mul_right (∑' z, ‖ψ z‖))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _)

theorem realEntry_same (D : TBData ι A) (R : D.RealData) (j : ι) (n n' : ℤ × ℤ) (α β : A) :
    D.realEntry R (j, n, α) (j, n', β) = D.hin j α β (n - n') := by
  unfold realEntry; rw [if_pos rfl]

theorem realEntry_other (D : TBData ι A) (R : D.RealData) {j k : ι} (hk : k ≠ j) (n n' : ℤ × ℤ)
    (α β : A) :
    D.realEntry R (j, n, α) (k, n', β) = R.hre j α k β (D.pos (j, n, α) - D.pos (k, n', β)) := by
  unfold realEntry; rw [if_neg (Ne.symm hk)]

/-- The interlayer block, summed against a vector. -/
theorem tsum_inter_vec (D : TBData ι A) (R : D.RealData) {ψ : Site ι A → ℂ}
    (hψ : Summable fun x ↦ ‖ψ x‖) (j k : ι) (α β : A) (p : ℂ) :
    ∑' n' : ℤ × ℤ, (∑' n : ℤ × ℤ, exp (-(I * (dot p (D.pos (j, n, α)) : ℝ)))
        * R.hre j α k β (D.pos (j, n, α) - D.pos (k, n', β))) * ψ (k, n', β)
      = ∑' m, D.cterm j α k β p m * D.bloch ψ k β (p + pt (D.b₁ j) (D.b₂ j) m) := by
  set E2 : ℤ × ℤ → ℤ × ℤ → ℂ := fun m n' ↦
    exp (-(I * (dot (p + pt (D.b₁ j) (D.b₂ j) m) (D.pos (k, n', β)) : ℝ))) with hE2
  have hS : ∀ n', ∑' n : ℤ × ℤ, exp (-(I * (dot p (D.pos (j, n, α)) : ℝ)))
        * R.hre j α k β (D.pos (j, n, α) - D.pos (k, n', β))
      = ∑' m, D.cterm j α k β p m * E2 m n' := fun n' ↦ by
    rw [← (D.hasSum_inter R j k α β (D.pos (k, n', β)) p).tsum_eq]
    rfl
  simp_rw [hS]
  have hsum : Summable (Function.uncurry fun (m n' : ℤ × ℤ) ↦
      D.cterm j α k β p m * E2 m n' * ψ (k, n', β)) := by
    refine Summable.of_norm ?_
    refine ((D.summable_norm_cterm j α k β p).mul_norm (summable_slice hψ k β)).congr
      fun q ↦ ?_
    simp only [Function.uncurry, hE2, norm_mul, norm_exp_neg_I_mul, mul_one]
  calc ∑' n', (∑' m, D.cterm j α k β p m * E2 m n') * ψ (k, n', β)
      = ∑' n', ∑' m, D.cterm j α k β p m * E2 m n' * ψ (k, n', β) := by
        refine tsum_congr fun n' ↦ ?_
        rw [← tsum_mul_right]
    _ = ∑' m, ∑' n', D.cterm j α k β p m * E2 m n' * ψ (k, n', β) := hsum.tsum_comm
    _ = ∑' m, D.cterm j α k β p m * D.bloch ψ k β (p + pt (D.b₁ j) (D.b₂ j) m) := by
        refine tsum_congr fun m ↦ ?_
        unfold bloch
        rw [← tsum_mul_left]
        refine tsum_congr fun n' ↦ ?_
        simp only [hE2]
        ring

/-- **Proposition 2.1 (intertwining relation), pointwise form.** For an absolutely summable
vector `ψ`, the layer Bloch transform of `Hψ` is given by the momentum space Hamiltonian (2.33):
the intralayer functions `h̃` act at the same momentum, and the interlayer coupling to layer
`k ≠ j` is `∑_{G ∈ ℛ_j^*} |Γ_j^*| e^{iG·τ_{jα}} ĥ_{kβ}^{jα}(p + G) [𝒢_k ψ]_β(p + G)`. -/
theorem bloch_Hmat (D : TBData ι A) (R : D.RealData) {ψ : Site ι A → ℂ}
    (hψ : Summable fun x ↦ ‖ψ x‖) (j : ι) (α : A) (p : ℂ) :
    D.bloch (D.Hmat R ψ) j α p
      = ∑ k, if k = j then ∑ β, D.intra j α β p * D.bloch ψ j β p
          else ∑ β, ∑' m, D.cterm j α k β p m * D.bloch ψ k β (p + pt (D.b₁ j) (D.b₂ j) m) := by
  set e : ℤ × ℤ → ℂ := fun n ↦ exp (-(I * (dot p (D.pos (j, n, α)) : ℝ))) with he
  have hen : ∀ n, ‖e n‖ = 1 := fun n ↦ norm_exp_neg_I_mul _
  have h1 : D.bloch (D.Hmat R ψ) j α p
      = ∑' n, ∑' y, e n * D.realEntry R (j, n, α) y * ψ y := by
    unfold bloch Hmat
    refine tsum_congr fun n ↦ ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun y ↦ ?_
    ring
  have hrow : ∀ y, (fun n ↦ ‖e n * D.realEntry R (j, n, α) y * ψ y‖)
      = fun n ↦ ‖D.realEntry R (j, n, α) y‖ * ‖ψ y‖ := fun y ↦ funext fun n ↦ by
    rw [norm_mul, norm_mul, hen, one_mul]
  have hF : Summable fun q : Site ι A × (ℤ × ℤ) ↦ ‖e q.2 * D.realEntry R (j, q.2, α) q.1 * ψ q.1‖ := by
    rw [summable_prod_of_nonneg (fun q ↦ norm_nonneg _)]
    refine ⟨fun y ↦ ?_, ?_⟩
    · show Summable fun n ↦ ‖e n * D.realEntry R (j, n, α) y * ψ y‖
      rw [hrow y]
      exact (D.col_tsum_le R j α y).1.mul_right _
    · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
        (hψ.mul_left (D.CR R))
      show ∑' n, ‖e n * D.realEntry R (j, n, α) y * ψ y‖ ≤ D.CR R * ‖ψ y‖
      rw [hrow y, tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (D.col_tsum_le R j α y).2 (norm_nonneg _)
  have h2 : ∑' n, ∑' y, e n * D.realEntry R (j, n, α) y * ψ y
      = ∑' y, (∑' n, e n * D.realEntry R (j, n, α) y) * ψ y := by
    rw [(hF.of_norm : Summable (Function.uncurry fun (y : Site ι A) (n : ℤ × ℤ) ↦
      e n * D.realEntry R (j, n, α) y * ψ y)).tsum_comm]
    refine tsum_congr fun y ↦ ?_
    rw [tsum_mul_right]
  have hSb : ∀ y, ‖∑' n, e n * D.realEntry R (j, n, α) y‖ ≤ D.CR R := fun y ↦ by
    have hs : Summable fun n ↦ ‖e n * D.realEntry R (j, n, α) y‖ :=
      (D.col_tsum_le R j α y).1.congr fun n ↦ by rw [norm_mul, hen, one_mul]
    refine (norm_tsum_le_tsum_norm hs).trans ?_
    have : (fun n ↦ ‖e n * D.realEntry R (j, n, α) y‖) = fun n ↦ ‖D.realEntry R (j, n, α) y‖ :=
      funext fun n ↦ by rw [norm_mul, hen, one_mul]
    rw [this]
    exact (D.col_tsum_le R j α y).2
  have h3 : Summable fun y ↦ ‖(∑' n, e n * D.realEntry R (j, n, α) y) * ψ y‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun y ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hSb y) (norm_nonneg _))
      (hψ.mul_left (D.CR R))
  rw [h1, h2, tsum_site h3]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = j
  · subst hk
    rw [if_pos rfl]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp_rw [D.realEntry_same R k, he, D.tsum_intra k α β]
    unfold bloch
    rw [← tsum_mul_left]
    refine tsum_congr fun n' ↦ ?_
    ring
  · rw [if_neg hk]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp_rw [D.realEntry_other R hk, he]
    exact D.tsum_inter_vec R hψ j k α β p

/-! ### Passage to the labels `Ω*` and the reciprocal Hamiltonian `Ĥ_q` -/

theorem cst_pos (D : TBData ι A) (t : ι) : 0 < D.cst t :=
  Real.sqrt_pos.mpr (abs_pos.mpr (D.hB t))

theorem cst_sq (D : TBData ι A) (t : ι) : (D.cst t : ℂ) * D.cst t = D.recipVol t := by
  rw [← Complex.ofReal_mul, ← pow_two, cst, Real.sq_sqrt (abs_nonneg _)]; rfl

/-- Quasi-periodicity of the Bloch transform. -/
theorem bloch_sub_recip (D : TBData ι A) (ψ : Site ι A → ℂ) (k : ι) (β : A) (p : ℂ)
    (m : ℤ × ℤ) :
    D.bloch ψ k β (p - pt (D.b₁ k) (D.b₂ k) m)
      = exp (I * (dot (pt (D.b₁ k) (D.b₂ k) m) (D.τ k β) : ℝ)) * D.bloch ψ k β p :=
  intra_quasiperiodic (fun n ↦ pt (D.a₁ k) (D.a₂ k) n) (fun n ↦ ψ (k, n, β)) (D.τ k β) _
    (fun n ↦ D.exp_dot_lattice k m n) p

/-- The vector `W_q ψ` on the labels: `[W_q ψ]_{(G,kβ)} = (c_k^*)⁻¹ [𝒢_k ψ]_β(q + ∑_t G_t)`. -/
noncomputable def Wq (D : TBData ι A) (q : ℂ) (ψ : Site ι A → ℂ) (y : D.toRModel.Lab) : ℂ :=
  ((D.cst y.1.lay : ℂ))⁻¹ * D.bloch ψ y.1.lay y.1.orb (q + ∑ t, y.1.G t)

theorem mem_recip (D : TBData ι A) {t : ι} {g : ℂ} (hg : g ∈ D.toRModel.Λ t) :
    ∃ m : ℤ × ℤ, g = pt (D.b₁ t) (D.b₂ t) m := by
  obtain ⟨m, hm⟩ := hg
  exact ⟨m, hm.symm⟩

theorem pt_mem_recip (D : TBData ι A) (t : ι) (m : ℤ × ℤ) :
    pt (D.b₁ t) (D.b₂ t) m ∈ D.toRModel.Λ t := ⟨m, rfl⟩

theorem pt_recip_injective (D : TBData ι A) (t : ι) :
    Function.Injective (pt (D.b₁ t) (D.b₂ t)) := by
  intro m n h
  by_contra hne
  have := sepConst_le_norm_sub (D.hB t) hne
  rw [h, sub_self, norm_zero] at this
  exact absurd this (not_le.mpr (sepConst_pos (D.hB t)))

/-- The labels coupled to the label `x` by a nonzero entry of `Ĥ_q`: the labels `(G, jβ)` of
the same layer, and for `k ≠ j` the labels with `G_j = G_m ∈ ℛ_j^*`, `G_k = 0` and the other
components those of `x`. -/
noncomputable def nbr (D : TBData ι A) (x : D.toRModel.Lab) :
    A ⊕ (({k // k ≠ x.1.lay} × A) × (ℤ × ℤ)) → D.toRModel.Lab
  | Sum.inl β => ⟨⟨x.1.lay, x.1.G, β⟩, x.2.1, x.2.2⟩
  | Sum.inr ((k, β), m) =>
      ⟨⟨k.1, fun t ↦ if t = x.1.lay then pt (D.b₁ x.1.lay) (D.b₂ x.1.lay) m
          else if t = k.1 then 0 else x.1.G t, β⟩,
        fun t ↦ by
          by_cases h1 : t = x.1.lay
          · subst h1; simp only [ite_true]; exact D.pt_mem_recip _ m
          · by_cases h2 : t = k.1
            · simp only [if_neg h1, if_pos h2]; exact zero_mem _
            · simp only [if_neg h1, if_neg h2]; exact x.2.1 t,
        by simp [k.2]⟩

theorem nbr_injective (D : TBData ι A) (x : D.toRModel.Lab) : Function.Injective (D.nbr x) := by
  rintro (β | ⟨⟨k, β⟩, m⟩) (β' | ⟨⟨k', β'⟩, m'⟩) h <;>
    have h1 := congrArg (fun y : D.toRModel.Lab ↦ y.1.lay) h <;>
    have h3 := congrArg (fun y : D.toRModel.Lab ↦ y.1.orb) h <;>
    have h2 := congrArg (fun y : D.toRModel.Lab ↦ y.1.G x.1.lay) h <;>
    dsimp only [nbr] at h1 h2 h3
  · rw [h3]
  · exact absurd h1.symm k'.2
  · exact absurd h1 k.2
  · simp only [if_pos rfl] at h2
    have hk : k = k' := Subtype.ext h1
    subst hk h3
    rw [D.pt_recip_injective _ h2]

theorem entry_eq_zero_of_not_mem (D : TBData ι A) (q : ℂ) (x y : D.toRModel.Lab)
    (hy : y ∉ Set.range (D.nbr x)) : D.toRModel.entry q x.1 y.1 = 0 := by
  unfold Hopping.entry
  by_cases hl : x.1.lay = y.1.lay
  · rw [if_pos hl]
    by_cases hG : x.1.G = y.1.G
    · exact absurd ⟨Sum.inl y.1.orb, Subtype.ext (Label.ext' hl hG rfl)⟩ hy
    · rw [if_neg hG]
  · rw [if_neg hl]
    by_cases h3 : ∀ t, t ≠ x.1.lay → t ≠ y.1.lay → y.1.G t = x.1.G t
    · exfalso
      obtain ⟨m, hm⟩ := D.mem_recip (y.2.1 x.1.lay)
      refine hy ⟨Sum.inr ((⟨y.1.lay, Ne.symm hl⟩, y.1.orb), m), Subtype.ext ?_⟩
      refine Label.ext' rfl (funext fun t ↦ ?_) rfl
      show (if t = x.1.lay then pt (D.b₁ x.1.lay) (D.b₂ x.1.lay) m
          else if t = y.1.lay then 0 else x.1.G t) = y.1.G t
      by_cases h1 : t = x.1.lay
      · rw [if_pos h1, h1, hm]
      · rw [if_neg h1]
        by_cases h2 : t = y.1.lay
        · rw [if_pos h2, h2, y.2.2]
        · rw [if_neg h2, h3 t h1 h2]
    · rw [if_neg h3]

theorem sum_G_nbr (D : TBData ι A) (x : D.toRModel.Lab) (k : {k // k ≠ x.1.lay}) (β : A)
    (m : ℤ × ℤ) :
    ∑ t, (D.nbr x (Sum.inr ((k, β), m))).1.G t
      = ∑ t, x.1.G t + pt (D.b₁ x.1.lay) (D.b₂ x.1.lay) m - x.1.G k.1 := by
  have e : ∀ t, (D.nbr x (Sum.inr ((k, β), m))).1.G t
      = x.1.G t + (if t = x.1.lay then pt (D.b₁ x.1.lay) (D.b₂ x.1.lay) m else 0)
        - (if t = k.1 then x.1.G k.1 else 0) := fun t ↦ by
    show (if t = x.1.lay then pt (D.b₁ x.1.lay) (D.b₂ x.1.lay) m
        else if t = k.1 then 0 else x.1.G t) = _
    by_cases h1 : t = x.1.lay
    · have h2 : t ≠ k.1 := fun h ↦ k.2 (h ▸ h1)
      rw [if_pos h1, if_pos h1, if_neg h2, h1, x.2.2]; ring
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : t = k.1
      · rw [if_pos h2, if_pos h2, h2]; ring
      · rw [if_neg h2, if_neg h2]; ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

theorem term_inl (D : TBData ι A) (q : ℂ) (ψ : Site ι A → ℂ)
    (x : D.toRModel.Lab) (β : A) :
    D.toRModel.entry q x.1 (D.nbr x (Sum.inl β)).1 * D.Wq q ψ (D.nbr x (Sum.inl β))
      = ((D.cst x.1.lay : ℂ))⁻¹ * (D.intra x.1.lay x.1.orb β (q + ∑ t, x.1.G t)
        * D.bloch ψ x.1.lay β (q + ∑ t, x.1.G t)) := by
  have he : D.toRModel.entry q x.1 (D.nbr x (Sum.inl β)).1
      = D.intra x.1.lay x.1.orb β (q + ∑ t, x.1.G t) := by
    unfold Hopping.entry
    show (if x.1.lay = x.1.lay then (if x.1.G = x.1.G then
      D.intra x.1.lay x.1.orb β (q + ∑ t, x.1.G t) else 0) else _) = _
    rw [if_pos rfl, if_pos rfl]
  rw [he]
  unfold Wq
  show _ * ((D.cst x.1.lay : ℂ)⁻¹ * D.bloch ψ x.1.lay β (q + ∑ t, x.1.G t)) = _
  ring

theorem term_inr (D : TBData ι A) (q : ℂ) (ψ : Site ι A → ℂ)
    (x : D.toRModel.Lab) (k : {k // k ≠ x.1.lay}) (β : A) (m : ℤ × ℤ) :
    D.toRModel.entry q x.1 (D.nbr x (Sum.inr ((k, β), m))).1 * D.Wq q ψ (D.nbr x (Sum.inr ((k, β), m)))
      = ((D.cst x.1.lay : ℂ))⁻¹ * (D.cterm x.1.lay x.1.orb k.1 β (q + ∑ t, x.1.G t) m
        * D.bloch ψ k.1 β (q + ∑ t, x.1.G t + pt (D.b₁ x.1.lay) (D.b₂ x.1.lay) m)) := by
  obtain ⟨m', hm'⟩ := D.mem_recip (x.2.1 k.1)
  have he : D.toRModel.entry q x.1 (D.nbr x (Sum.inr ((k, β), m))).1
      = (D.cst x.1.lay : ℂ) * D.cst k.1
        * exp (I * ((dot (pt (D.b₁ x.1.lay) (D.b₂ x.1.lay) m) (D.τ x.1.lay x.1.orb) : ℂ)
          - (dot (x.1.G k.1) (D.τ k.1 β) : ℂ)))
        * D.hhat x.1.lay x.1.orb k.1 β
          (q + pt (D.b₁ x.1.lay) (D.b₂ x.1.lay) m + ∑ t, x.1.G t) := by
    unfold Hopping.entry
    have hne : ¬ x.1.lay = (D.nbr x (Sum.inr ((k, β), m))).1.lay := fun h ↦ k.2 h.symm
    rw [if_neg hne]
    have hc : ∀ t, t ≠ x.1.lay → t ≠ (D.nbr x (Sum.inr ((k, β), m))).1.lay →
        (D.nbr x (Sum.inr ((k, β), m))).1.G t = x.1.G t := fun t h1 h2 ↦ by
      show (if t = x.1.lay then _ else if t = k.1 then 0 else x.1.G t) = _
      rw [if_neg h1, if_neg (show t ≠ k.1 from h2)]
    rw [if_pos hc]
    show (D.cst x.1.lay : ℂ) * D.cst k.1 * exp (I * ((dot (if x.1.lay = x.1.lay then
        pt (D.b₁ x.1.lay) (D.b₂ x.1.lay) m
        else if x.1.lay = k.1 then 0 else x.1.G x.1.lay) (D.τ x.1.lay x.1.orb) : ℂ)
        - (dot (x.1.G k.1) (D.τ k.1 β) : ℂ)))
        * D.hhat x.1.lay x.1.orb k.1 β (q + (if x.1.lay = x.1.lay then
          pt (D.b₁ x.1.lay) (D.b₂ x.1.lay) m
          else if x.1.lay = k.1 then 0 else x.1.G x.1.lay) + ∑ t, x.1.G t) = _
    rw [if_pos rfl]
  have hw : D.Wq q ψ (D.nbr x (Sum.inr ((k, β), m)))
      = ((D.cst k.1 : ℂ))⁻¹ * (exp (I * (dot (x.1.G k.1) (D.τ k.1 β) : ℝ))
        * D.bloch ψ k.1 β (q + ∑ t, x.1.G t + pt (D.b₁ x.1.lay) (D.b₂ x.1.lay) m)) := by
    unfold Wq
    show ((D.cst k.1 : ℂ))⁻¹ * D.bloch ψ k.1 β (q + ∑ t, (D.nbr x (Sum.inr ((k, β), m))).1.G t) = _
    rw [D.sum_G_nbr x k β m, hm', ← D.bloch_sub_recip ψ k.1 β _ m']
    congr 2
    ring
  rw [he, hw]
  have hck : (D.cst k.1 : ℂ) ≠ 0 := by exact_mod_cast (D.cst_pos k.1).ne'
  have hcj : (D.cst x.1.lay : ℂ) ≠ 0 := by exact_mod_cast (D.cst_pos x.1.lay).ne'
  unfold cterm
  rw [← D.cst_sq x.1.lay]
  have hpG : q + pt (D.b₁ x.1.lay) (D.b₂ x.1.lay) m + ∑ t, x.1.G t
      = q + ∑ t, x.1.G t + pt (D.b₁ x.1.lay) (D.b₂ x.1.lay) m := by ring
  rw [hpG]
  have hexp : exp (I * ((dot (pt (D.b₁ x.1.lay) (D.b₂ x.1.lay) m) (D.τ x.1.lay x.1.orb) : ℂ)
          - (dot (x.1.G k.1) (D.τ k.1 β) : ℂ))) * exp (I * (dot (x.1.G k.1) (D.τ k.1 β) : ℝ))
      = exp (I * (dot (pt (D.b₁ x.1.lay) (D.b₂ x.1.lay) m) (D.τ x.1.lay x.1.orb) : ℝ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [← hexp]
  field_simp

/-- **Proposition 2.1 on the labels.** For an absolutely summable vector `ψ`,
`[W_q(Hψ)]_x = ∑_y [Ĥ_q]_{x,y} [W_q ψ]_y` for every label `x ∈ Ω*`. -/
theorem hasSum_Wq_Hmat (D : TBData ι A) (R : D.RealData) {ψ : Site ι A → ℂ}
    (hψ : Summable fun x ↦ ‖ψ x‖) (q : ℂ) (x : D.toRModel.Lab) :
    HasSum (fun y : D.toRModel.Lab ↦ D.toRModel.entry q x.1 y.1 * D.Wq q ψ y)
      (D.Wq q (D.Hmat R ψ) x) := by
  set f := fun y : D.toRModel.Lab ↦ D.toRModel.entry q x.1 y.1 * D.Wq q ψ y with hf
  rw [← (D.nbr_injective x).hasSum_iff fun y hy ↦ by
    simp only [hf]; rw [D.entry_eq_zero_of_not_mem q x y hy, zero_mul]]
  have h1 : HasSum ((f ∘ D.nbr x) ∘ Sum.inl) (∑ β, (D.cst x.1.lay : ℂ)⁻¹
      * (D.intra x.1.lay x.1.orb β (q + ∑ t, x.1.G t)
        * D.bloch ψ x.1.lay β (q + ∑ t, x.1.G t))) := by
    convert hasSum_fintype ((f ∘ D.nbr x) ∘ Sum.inl) using 1
    exact Finset.sum_congr rfl fun β _ ↦ (D.term_inl q ψ x β).symm
  set g : ({k // k ≠ x.1.lay} × A) × (ℤ × ℤ) → ℂ := fun c ↦ (D.cst x.1.lay : ℂ)⁻¹
    * (D.cterm x.1.lay x.1.orb c.1.1.1 c.1.2 (q + ∑ t, x.1.G t) c.2
      * D.bloch ψ c.1.1.1 c.1.2 (q + ∑ t, x.1.G t + pt (D.b₁ x.1.lay) (D.b₂ x.1.lay) c.2))
    with hgdef
  have hg : (f ∘ D.nbr x) ∘ Sum.inr = g := funext fun c ↦ by
    obtain ⟨⟨k, β⟩, m⟩ := c
    exact D.term_inr q ψ x k β m
  have hgs : Summable g := by
    refine Summable.of_norm ?_
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun kb ↦ ?_, Summable.of_finite⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((D.summable_norm_cterm x.1.lay x.1.orb kb.1.1 kb.2 (q + ∑ t, x.1.G t)).mul_left
        (‖(D.cst x.1.lay : ℂ)⁻¹‖ * ∑' z, ‖ψ z‖))
    simp only [hgdef, norm_mul]
    have hb := D.norm_bloch_le hψ kb.1.1 kb.2
      (q + ∑ t, x.1.G t + pt (D.b₁ x.1.lay) (D.b₂ x.1.lay) m)
    have h0 := norm_nonneg ((D.cst x.1.lay : ℂ)⁻¹)
    have h00 := norm_nonneg (D.cterm x.1.lay x.1.orb kb.1.1 kb.2 (q + ∑ t, x.1.G t) m)
    calc ‖(D.cst x.1.lay : ℂ)⁻¹‖ * (‖D.cterm x.1.lay x.1.orb kb.1.1 kb.2 (q + ∑ t, x.1.G t) m‖
          * ‖D.bloch ψ kb.1.1 kb.2 (q + ∑ t, x.1.G t + pt (D.b₁ x.1.lay) (D.b₂ x.1.lay) m)‖)
        ≤ ‖(D.cst x.1.lay : ℂ)⁻¹‖ * (‖D.cterm x.1.lay x.1.orb kb.1.1 kb.2 (q + ∑ t, x.1.G t) m‖
          * ∑' z, ‖ψ z‖) := by gcongr
      _ = _ := by ring
  have h2 : HasSum ((f ∘ D.nbr x) ∘ Sum.inr)
      (∑ k : {k // k ≠ x.1.lay}, ∑ β, ∑' m, g ((k, β), m)) := by
    rw [hg]
    convert hgs.hasSum using 1
    rw [hgs.tsum_prod, tsum_fintype, Fintype.sum_prod_type]
  convert h1.sum h2 using 1
  unfold Wq
  rw [D.bloch_Hmat R hψ x.1.lay x.1.orb, Fintype.sum_eq_add_sum_subtype_ne _ x.1.lay, if_pos rfl,
    mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [if_neg k.2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [← tsum_mul_left]

end TBData


end DosProofs
