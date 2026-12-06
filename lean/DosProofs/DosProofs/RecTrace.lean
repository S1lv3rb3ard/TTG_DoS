import DosProofs.RealTrace
import DosProofs.ErrorN
set_option linter.deprecated false
set_option linter.unusedSectionVars false

/-!
# Theorem 2.14 (`Tr f(Ĥ_0) = 𝒯 f(Ĥ)`), Lemma 2.1 and Corollary 2.1

* `norm_sub_one_mul_sum_le_shift`: the shift estimate of Lemma S2.2 for a finite set `B` in an
  abelian group whose intersections with the lines in the direction `s` are intervals.
* `mball b₁ b₂ r`: the coordinates `m` of the vectors `(G_t)_t = (m_t^1 b_{1t} + m_t^2 b_{2t})_t`
  with `‖⊕_t G_t‖₂ < r` (the set `Ω_r^*` of the manuscript, for one layer and one orbital).
* `mball_char_tendsto_zero`, `mball_char_tendsto_one`: averages of characters over `mball`.
* `TBData.exists_trig_near`: continuous `ℛ_j^*`-periodic functions are uniform limits of
  trigonometric polynomials (density of `span mFourier` on the torus).
* `TBData.tendsto_avg_periodic`: equidistribution of `∑_{t ≠ j} G_t` over `Ω_r^*`.
* `TBData.lab`, `lab_injective`, `exists_lab`, `mem_mb_iff`: the coordinates enumerate `Ω_r^*`.
* `TBData.card_mb_eq`: for rotated layers `#Ω_{jr}^*` does not depend on `j`.
* `TBData.trace_rec_eq_calT`: **Theorem 2.14**, `Tr f(Ĥ_0) = 𝒯 f(Ĥ)`.
* `TBData.trace_eq_calT_eq_trace`: **Theorem 2.14**, both equalities.
* `TBData.tendsto_ergAvg`, `ergInner_unfold`, `ergInner_conj`, `ergInner_lin`,
  `ergInner_self_nonneg`, `unfold_eq_zero_of_ergInner`: **Lemma 2.1**.
* `TBData.dos_eq_calT`: **Corollary 2.1**, `𝒟̂_ε(E) = 𝒯 δ_ε(E - Ĥ) = 𝒟_ε(E)`, real.

Hypotheses: `Incomm` and `IncommR` (Assumption 2.3 for the reciprocal and the real lattices),
`Rotated` (the layers are rotations of one lattice), `RealData` (`ĥ` is the Fourier transform of
continuous exponentially decaying hopping functions), and at least two layers.
-/

namespace DosProofs

open Complex ComplexConjugate MeasureTheory Filter Topology Finset

/-! ### The shift estimate -/

section Shift

variable {X : Type*} [AddCommGroup X] [DecidableEq X]

/-- **The shift estimate.** Let `B` be finite, `k : X →+ ℤ` with `k s = 1`, and let the lines
`x + ℤ s` meet `B` in intervals. For `χ` of modulus `1` with `χ(x + s) = z χ(x)`,
`‖z - 1‖ ‖∑_{x ∈ B} χ x‖ ≤ 2 #(B projected along s)`. -/
theorem norm_sub_one_mul_sum_le_shift (B : Finset X) (s : X) (k : X →+ ℤ) (hk : k s = 1)
    (hconv : ∀ x (n i : ℕ), i ≤ n → x ∈ B → x + (n : ℤ) • s ∈ B → x + (i : ℤ) • s ∈ B)
    (χ : X → ℂ) (hχ : ∀ x, ‖χ x‖ = 1) (z : ℂ) (hz : ∀ x, χ (x + s) = z * χ x) :
    ‖z - 1‖ * ‖∑ x ∈ B, χ x‖ ≤ 2 * #(B.image fun x ↦ x - k x • s) := by
  set P := fun x : X ↦ x - k x • s with hP
  have hPs : ∀ x, P (x - s) = P x := fun x ↦ by
    simp only [hP, map_sub, hk, sub_smul, one_smul]; abel
  have hshift : z * ∑ x ∈ B, χ x = ∑ x ∈ B.image (· + s), χ x := by
    rw [sum_image fun x _ y _ h ↦ add_right_cancel h, mul_sum]
    exact sum_congr rfl fun x _ ↦ (hz x).symm
  have hdiff : (z - 1) * ∑ x ∈ B, χ x
      = ∑ x ∈ B.image (· + s) \ B, χ x - ∑ x ∈ B \ B.image (· + s), χ x := by
    rw [sub_mul, one_mul, hshift, sum_sdiff_sub_sum_sdiff]
  have hmem : ∀ x, x ∈ B.image (· + s) ↔ x - s ∈ B := fun x ↦ by
    rw [mem_image]
    exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h ↦ ⟨x - s, h, by abel⟩⟩
  -- two points on one line differ by a multiple of `s`
  have hline : ∀ x y, P x = P y → y = x + (k y - k x) • s := fun x y h ↦ by
    simp only [hP] at h
    rw [sub_smul]
    calc y = (y - k y • s) + k y • s := by abel
      _ = (x - k x • s) + k y • s := by rw [h]
      _ = x + (k y • s - k x • s) := by abel
  -- convexity in the form: `x ∈ B`, `x + n s ∈ B`, `0 < n` imply `x + s ∈ B` and `x + (n-1) s ∈ B`
  have hstep : ∀ x (n : ℤ), 0 < n → x ∈ B → x + n • s ∈ B → x + s ∈ B ∧ x + (n - 1) • s ∈ B :=
    fun x n hn hx hxn ↦ by
      obtain ⟨n', rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
      have h1 := hconv x n' 1 (by omega) hx hxn
      have h2 := hconv x n' (n' - 1) (by omega) hx hxn
      refine ⟨by simpa using h1, ?_⟩
      have : ((n' - 1 : ℕ) : ℤ) = (n' : ℤ) - 1 := by omega
      rwa [this] at h2
  have hcard1 : #(B \ B.image (· + s)) ≤ #(B.image P) := by
    refine card_le_card_of_injOn P (fun x hx ↦ mem_image_of_mem P (mem_sdiff.mp hx).1) ?_
    intro x hx y hy hxy
    have hx' := mem_sdiff.mp hx
    have hy' := mem_sdiff.mp hy
    have key : ∀ x y, x ∈ B → y ∈ B → y ∉ B.image (· + s) → P x = P y → ¬ 0 < k y - k x := by
      intro x y hxB hyB hyn hP' hlt
      apply hyn
      rw [hmem]
      obtain ⟨n, hn, hy⟩ : ∃ n, n = k y - k x ∧ y = x + n • s := ⟨_, rfl, hline x y hP'⟩
      rw [← hn] at hlt
      rw [hy] at hyB ⊢
      have := (hstep x n hlt hxB hyB).2
      convert this using 1
      rw [sub_smul, one_smul]; abel
    have h1 := key x y hx'.1 hy'.1 hy'.2 hxy
    have h2 := key y x hy'.1 hx'.1 hx'.2 hxy.symm
    have he : k y - k x = 0 := by omega
    rw [hline x y hxy, he, zero_smul, add_zero]
  have hcard2 : #(B.image (· + s) \ B) ≤ #(B.image P) := by
    refine card_le_card_of_injOn P (fun x hx ↦ ?_) ?_
    · rw [← hPs x]; exact mem_image_of_mem P ((hmem x).mp (mem_sdiff.mp hx).1)
    intro x hx y hy hxy
    have hx' := mem_sdiff.mp hx
    have hy' := mem_sdiff.mp hy
    have key : ∀ x y, x - s ∈ B → y - s ∈ B → x ∉ B → P x = P y → ¬ 0 < k y - k x := by
      intro x y hxB hyB hxn hP' hlt
      apply hxn
      obtain ⟨n, hn, hy⟩ : ∃ n, n = k y - k x ∧ y = x + n • s := ⟨_, rfl, hline x y hP'⟩
      rw [← hn] at hlt
      have hyB' : (x - s) + n • s ∈ B := by
        convert hyB using 1; rw [hy]; abel
      have := (hstep (x - s) n hlt hxB hyB').1
      simpa using this
    have h1 := key x y ((hmem x).mp hx'.1) ((hmem y).mp hy'.1) hx'.2 hxy
    have h2 := key y x ((hmem y).mp hy'.1) ((hmem x).mp hx'.1) hy'.2 hxy.symm
    have he : k y - k x = 0 := by omega
    rw [hline x y hxy, he, zero_smul, add_zero]
  have hn : ∀ S : Finset X, ‖∑ x ∈ S, χ x‖ ≤ #S := fun S ↦ by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    rw [sum_congr rfl fun x _ ↦ hχ x, sum_const, nsmul_eq_mul, mul_one]
  rw [← Complex.norm_mul, hdiff]
  refine (norm_sub_le _ _).trans ?_
  have := hn (B.image (· + s) \ B)
  have := hn (B \ B.image (· + s))
  have : (#(B.image (· + s) \ B) : ℝ) ≤ #(B.image P) := by exact_mod_cast hcard2
  have : (#(B \ B.image (· + s)) : ℝ) ≤ #(B.image P) := by exact_mod_cast hcard1
  linarith

end Shift


/-! ### Boxes and coordinate directions in `(ℤ²)^κ` -/

section Coord

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The box `[-K, K]^{2|κ|}`. -/
def box (K : ℕ) : Finset (κ → ℤ × ℤ) :=
  Fintype.piFinset fun _ ↦ Icc (-(K : ℤ)) K ×ˢ Icc (-(K : ℤ)) K

theorem card_box (K : ℕ) : #(box (κ := κ) K) = (2 * K + 1) ^ (2 * Fintype.card κ) := by
  rw [box, Fintype.card_piFinset, prod_const, card_product, Int.card_Icc, card_univ]
  have : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
  rw [this, ← sq, ← pow_mul]

/-- A coordinate direction: the shift `s = e_{t₀} u` and the coordinate `k` with `k s = 1`. -/
structure Dir (κ : Type*) where
  t₀ : κ
  u : ℤ × ℤ
  c : ℤ × ℤ →+ ℤ
  hc : c u = 1
  proj_mem : ∀ (K : ℕ) (p : ℤ × ℤ), p ∈ Icc (-(K : ℤ)) K ×ˢ Icc (-(K : ℤ)) K →
    p - c p • u ∈ Icc (-(K : ℤ)) K ×ˢ Icc (-(K : ℤ)) K
  add_mem : ∀ (K : ℕ) (p : ℤ × ℤ) (n : ℤ), p ∈ Icc (-(K : ℤ)) K ×ˢ Icc (-(K : ℤ)) K → c p = 0 →
    n ∈ Icc (-(K : ℤ)) K → p + n • u ∈ Icc (-(K : ℤ)) K ×ˢ Icc (-(K : ℤ)) K

/-- The first coordinate of the component `t₀`. -/
def dirFst (t₀ : κ) : Dir κ where
  t₀ := t₀
  u := (1, 0)
  c := AddMonoidHom.fst ℤ ℤ
  hc := rfl
  proj_mem := fun K p hp ↦ by
    simp only [mem_product, mem_Icc] at hp ⊢
    simp only [AddMonoidHom.coe_fst, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
      Prod.fst_sub, Prod.snd_sub, sub_self, sub_zero]
    omega
  add_mem := fun K p n hp hc hn ↦ by
    simp only [mem_product, mem_Icc, AddMonoidHom.coe_fst] at hp hn hc ⊢
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.fst_add, Prod.snd_add,
      add_zero]
    omega

/-- The second coordinate of the component `t₀`. -/
def dirSnd (t₀ : κ) : Dir κ where
  t₀ := t₀
  u := (0, 1)
  c := AddMonoidHom.snd ℤ ℤ
  hc := rfl
  proj_mem := fun K p hp ↦ by
    simp only [mem_product, mem_Icc] at hp ⊢
    simp only [AddMonoidHom.coe_snd, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
      Prod.fst_sub, Prod.snd_sub, sub_self, sub_zero]
    omega
  add_mem := fun K p n hp hc hn ↦ by
    simp only [mem_product, mem_Icc, AddMonoidHom.coe_snd] at hp hn hc ⊢
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.fst_add, Prod.snd_add,
      zero_add]
    omega

namespace Dir

variable (e : Dir κ)

/-- The shift vector `e_{t₀} u`. -/
def s : κ → ℤ × ℤ := Pi.single e.t₀ e.u

/-- The coordinate `m ↦ c(m_{t₀})`. -/
def k : (κ → ℤ × ℤ) →+ ℤ := e.c.comp (Pi.evalAddMonoidHom (fun _ ↦ ℤ × ℤ) e.t₀)

theorem k_apply (m : κ → ℤ × ℤ) : e.k m = e.c (m e.t₀) := rfl

theorem k_s : e.k e.s = 1 := by
  rw [k_apply, s, Pi.single_eq_same, e.hc]

theorem proj_mem_box {K : ℕ} {m : κ → ℤ × ℤ} (hm : m ∈ box K) : m - e.k m • e.s ∈ box K := by
  rw [box, Fintype.mem_piFinset] at hm ⊢
  intro t
  by_cases ht : t = e.t₀
  · subst ht
    simp only [Pi.sub_apply, Pi.smul_apply, s, Pi.single_eq_same, k_apply]
    exact e.proj_mem K _ (hm _)
  · simp only [Pi.sub_apply, Pi.smul_apply, s, Pi.single_eq_of_ne ht, smul_zero, sub_zero]
    exact hm t

/-- The slice `k = 0` of the box has at most `#box / (2K + 1)` points. -/
theorem card_slice_mul_le (K : ℕ) :
    #((box (κ := κ) K).filter fun m ↦ e.k m = 0) * (2 * K + 1) ≤ #(box (κ := κ) K) := by
  have hI : #(Icc (-(K : ℤ)) K) = 2 * K + 1 := by rw [Int.card_Icc]; omega
  rw [← hI, ← card_product]
  refine card_le_card_of_injOn (fun p ↦ p.1 + p.2 • e.s) (fun p hp ↦ ?_) ?_
  · rw [coe_product, Set.mem_prod, coe_filter, Set.mem_setOf_eq] at hp
    obtain ⟨⟨hm, hk⟩, hn⟩ := hp
    simp only [mem_coe] at hm hn
    simp only [mem_coe]
    rw [box, Fintype.mem_piFinset] at hm ⊢
    intro t
    by_cases ht : t = e.t₀
    · subst ht
      simp only [Pi.add_apply, Pi.smul_apply, s, Pi.single_eq_same]
      exact e.add_mem K _ _ (hm _) hk hn
    · simp only [Pi.add_apply, Pi.smul_apply, s, Pi.single_eq_of_ne ht, smul_zero, add_zero]
      exact hm t
  · intro p hp q hq hpq
    rw [coe_product, Set.mem_prod, coe_filter, Set.mem_setOf_eq] at hp hq
    have h1 : e.k (p.1 + p.2 • e.s) = e.k (q.1 + q.2 • e.s) := congrArg e.k hpq
    simp only [map_add, map_zsmul, e.k_s, smul_eq_mul, mul_one, hp.1.2, hq.1.2, zero_add] at h1
    have h2 : p.1 = q.1 := by
      have := hpq; simp only [h1] at this; exact add_right_cancel this
    exact Prod.ext h2 h1

/-- **The shift estimate on a box**: if `B ⊆ box K` meets the lines in the direction `s` in
intervals, `‖z - 1‖ ‖∑_{m ∈ B} χ m‖ (2K + 1) ≤ 2 #box`. -/
theorem norm_sum_le_box {K : ℕ} (B : Finset (κ → ℤ × ℤ)) (hB : B ⊆ box K)
    (hconv : ∀ x (n i : ℕ), i ≤ n → x ∈ B → x + (n : ℤ) • e.s ∈ B → x + (i : ℤ) • e.s ∈ B)
    (χ : (κ → ℤ × ℤ) → ℂ) (hχ : ∀ x, ‖χ x‖ = 1) (z : ℂ) (hz : ∀ x, χ (x + e.s) = z * χ x) :
    ‖z - 1‖ * ‖∑ x ∈ B, χ x‖ * (2 * K + 1) ≤ 2 * #(box (κ := κ) K) := by
  have h1 := norm_sub_one_mul_sum_le_shift B e.s e.k e.k_s hconv χ hχ z hz
  have h2 : B.image (fun x ↦ x - e.k x • e.s) ⊆ (box K).filter fun m ↦ e.k m = 0 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [mem_filter]
    refine ⟨e.proj_mem_box (hB hx), ?_⟩
    rw [map_sub, map_zsmul, e.k_s, smul_eq_mul, mul_one, sub_self]
  have h3 : (#(B.image fun x ↦ x - e.k x • e.s) : ℝ) * (2 * K + 1) ≤ #(box (κ := κ) K) := by
    have := (Nat.mul_le_mul_right (2 * K + 1) (card_le_card h2)).trans (e.card_slice_mul_le K)
    exact_mod_cast this
  have h0 : (0 : ℝ) ≤ 2 * K + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 h0]

end Dir

end Coord


/-! ### The balls `Ω_r^*` in the coordinates of several lattices -/

section MBall

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b₁ b₂ : κ → ℂ)

/-- `‖⊕_t G_t‖₂²` for `G_t = m_t^1 b_{1t} + m_t^2 b_{2t}`. -/
noncomputable def qn (m : κ → ℤ × ℤ) : ℝ := ∑ t, ‖pt (b₁ t) (b₂ t) (m t)‖ ^ 2

/-- A box size that contains the ball of radius `r`. -/
noncomputable def mbox (r : ℝ) : ℕ := univ.sup fun t ↦ boxSize (b₁ t) (b₂ t) r

/-- The coordinates `m` with `‖⊕_t G_t‖₂ < r`. -/
noncomputable def mball (r : ℝ) : Finset (κ → ℤ × ℤ) :=
  (box (mbox b₁ b₂ r)).filter fun m ↦ √(qn b₁ b₂ m) < r

variable {b₁ b₂}

theorem qn_nonneg (m : κ → ℤ × ℤ) : 0 ≤ qn b₁ b₂ m := sum_nonneg fun _ _ ↦ sq_nonneg _

theorem norm_pt_le_sqrt_qn (m : κ → ℤ × ℤ) (t : κ) :
    ‖pt (b₁ t) (b₂ t) (m t)‖ ≤ √(qn b₁ b₂ m) := by
  rw [← Real.sqrt_sq (norm_nonneg (pt (b₁ t) (b₂ t) (m t)))]
  exact Real.sqrt_le_sqrt (single_le_sum (f := fun t ↦ ‖pt (b₁ t) (b₂ t) (m t)‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ t))

theorem mem_mball (hB : ∀ t, (conj (b₁ t) * b₂ t).im ≠ 0) (r : ℝ) (m : κ → ℤ × ℤ) :
    m ∈ mball b₁ b₂ r ↔ √(qn b₁ b₂ m) < r := by
  rw [mball, mem_filter]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [box, Fintype.mem_piFinset]
  intro t
  have hp := (norm_pt_le_sqrt_qn m t).trans_lt h
  obtain ⟨h1, h2⟩ := abs_coord_le (hB t) (m t) hp
  have hK : r * (‖b₁ t‖ + ‖b₂ t‖) / |((starRingEnd ℂ) (b₁ t) * b₂ t).im| ≤ (mbox b₁ b₂ r : ℝ) :=
    (Nat.le_ceil _).trans (by
      have hle : boxSize (b₁ t) (b₂ t) r ≤ mbox b₁ b₂ r :=
        Finset.le_sup (f := fun t ↦ boxSize (b₁ t) (b₂ t) r) (mem_univ t)
      unfold boxSize at hle
      exact_mod_cast hle)
  have h1' := abs_le.mp (h1.trans hK)
  have h2' := abs_le.mp (h2.trans hK)
  rw [mem_product, mem_Icc, mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact_mod_cast h1'.1
  · exact_mod_cast h1'.2
  · exact_mod_cast h2'.1
  · exact_mod_cast h2'.2

theorem sq_norm_convex (A V : ℂ) {i n : ℝ} (hi : 0 ≤ i) (hin : i ≤ n) :
    n * ‖A + (i : ℂ) * V‖ ^ 2 ≤ (n - i) * ‖A‖ ^ 2 + i * ‖A + (n : ℂ) * V‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re,
    ofReal_im, zero_mul, sub_zero, add_zero]
  have hn : 0 ≤ n := hi.trans hin
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hn hi) (sub_nonneg.mpr hin))
    (add_nonneg (sq_nonneg V.re) (sq_nonneg V.im))]

theorem pt_zsmul (a b : ℂ) (n : ℤ) (p : ℤ × ℤ) : pt a b (n • p) = (n : ℂ) * pt a b p := by
  simp only [pt, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; push_cast; ring

/-- The lines meet the ball in intervals (convexity of the norm). -/
theorem mball_conv (hB : ∀ t, (conj (b₁ t) * b₂ t).im ≠ 0) (r : ℝ) (s : κ → ℤ × ℤ)
    (x : κ → ℤ × ℤ) (n i : ℕ) (hin : i ≤ n) (hx : x ∈ mball b₁ b₂ r)
    (hxn : x + (n : ℤ) • s ∈ mball b₁ b₂ r) : x + (i : ℤ) • s ∈ mball b₁ b₂ r := by
  rw [mem_mball hB] at hx hxn ⊢
  have hr : 0 < r := (Real.sqrt_nonneg _).trans_lt hx
  rw [Real.sqrt_lt' hr] at hx hxn ⊢
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have : i = 0 := by omega
    subst this; simpa using hx
  have hterm : ∀ (j : ℕ) t, pt (b₁ t) (b₂ t) ((x + (j : ℤ) • s) t)
      = pt (b₁ t) (b₂ t) (x t) + ((j : ℝ) : ℂ) * pt (b₁ t) (b₂ t) (s t) := fun j t ↦ by
    rw [Pi.add_apply, Pi.smul_apply, pt_add, pt_zsmul]; push_cast; ring
  have hc : (n : ℝ) * qn b₁ b₂ (x + (i : ℤ) • s)
      ≤ (n - i) * qn b₁ b₂ x + i * qn b₁ b₂ (x + (n : ℤ) • s) := by
    unfold qn
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t _ ↦ ?_
    rw [hterm, hterm]
    exact sq_norm_convex _ _ (Nat.cast_nonneg i) (by exact_mod_cast hin)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
  have hi' : (i : ℝ) ≤ n := by exact_mod_cast hin
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have : (n : ℝ) * qn b₁ b₂ (x + (i : ℤ) • s) < n * r ^ 2 := by
    rcases eq_or_lt_of_le hi0 with h | h
    · nlinarith [mul_lt_mul_of_pos_left hx hn']
    · nlinarith [mul_lt_mul_of_pos_left hxn h, mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr hi')]
  exact lt_of_mul_lt_mul_left this hn'.le

theorem mball_subset_box (r : ℝ) : mball b₁ b₂ r ⊆ box (mbox b₁ b₂ r) := filter_subset _ _

theorem mbox_le (hB : ∀ t, (conj (b₁ t) * b₂ t).im ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    (mbox b₁ b₂ r : ℝ) ≤ (∑ t, (‖b₁ t‖ + ‖b₂ t‖) / |(conj (b₁ t) * b₂ t).im|) * r + 1 := by
  have h : mbox b₁ b₂ r ≤ ⌈(∑ t, (‖b₁ t‖ + ‖b₂ t‖) / |(conj (b₁ t) * b₂ t).im|) * r⌉₊ := by
    refine Finset.sup_le fun t _ ↦ Nat.ceil_mono ?_
    have hs : (‖b₁ t‖ + ‖b₂ t‖) / |(conj (b₁ t) * b₂ t).im|
        ≤ ∑ t, (‖b₁ t‖ + ‖b₂ t‖) / |(conj (b₁ t) * b₂ t).im| :=
      single_le_sum (f := fun t ↦ (‖b₁ t‖ + ‖b₂ t‖) / |(conj (b₁ t) * b₂ t).im|)
        (fun t _ ↦ by positivity) (mem_univ t)
    calc r * (‖b₁ t‖ + ‖b₂ t‖) / |(conj (b₁ t) * b₂ t).im|
        = (‖b₁ t‖ + ‖b₂ t‖) / |(conj (b₁ t) * b₂ t).im| * r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs hr
  refine (Nat.cast_le.mpr h).trans ?_
  exact (Nat.ceil_lt_add_one (by positivity)).le

/-- The constant `c = ∑_t (‖b_{1t}‖ + ‖b_{2t}‖) + 1`. -/
noncomputable def cb (b₁ b₂ : κ → ℂ) : ℝ := ∑ t, (‖b₁ t‖ + ‖b₂ t‖) + 1

theorem cb_pos : 0 < cb b₁ b₂ := by
  unfold cb
  have h : (0 : ℝ) ≤ ∑ t, (‖b₁ t‖ + ‖b₂ t‖) :=
    sum_nonneg fun t _ ↦ add_nonneg (norm_nonneg (b₁ t)) (norm_nonneg (b₂ t))
  linarith

/-- The box of size `⌊r/(2c(|κ|+1))⌋` lies in the ball of radius `r`. -/
theorem box_subset_mball (hB : ∀ t, (conj (b₁ t) * b₂ t).im ≠ 0) {r : ℝ} (hr : 0 < r) :
    box ⌊r / (2 * cb b₁ b₂ * (Fintype.card κ + 1))⌋₊ ⊆ mball b₁ b₂ r := by
  set K := ⌊r / (2 * cb b₁ b₂ * (Fintype.card κ + 1))⌋₊ with hK
  have hc := cb_pos (b₁ := b₁) (b₂ := b₂)
  have hκ : (0 : ℝ) < Fintype.card κ + 1 := by positivity
  have hKle : (K : ℝ) * (2 * cb b₁ b₂ * (Fintype.card κ + 1)) ≤ r := by
    rw [← le_div_iff₀ (by positivity)]; exact Nat.floor_le (by positivity)
  intro m hm
  rw [box, Fintype.mem_piFinset] at hm
  rw [mem_mball hB]
  have ht : ∀ t, ‖pt (b₁ t) (b₂ t) (m t)‖ ≤ K * cb b₁ b₂ := fun t ↦ by
    have h := hm t
    rw [mem_product, mem_Icc, mem_Icc] at h
    have h1 : |((m t).1 : ℝ)| ≤ K := by
      rw [abs_le]; constructor
      · exact_mod_cast h.1.1
      · exact_mod_cast h.1.2
    have h2 : |((m t).2 : ℝ)| ≤ K := by
      rw [abs_le]; constructor
      · exact_mod_cast h.2.1
      · exact_mod_cast h.2.2
    have hsum : ‖b₁ t‖ + ‖b₂ t‖ ≤ cb b₁ b₂ := by
      unfold cb
      have h' : ‖b₁ t‖ + ‖b₂ t‖ ≤ ∑ t, (‖b₁ t‖ + ‖b₂ t‖) :=
        single_le_sum (f := fun t ↦ ‖b₁ t‖ + ‖b₂ t‖)
          (fun t _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (mem_univ t)
      linarith
    calc ‖pt (b₁ t) (b₂ t) (m t)‖ ≤ ‖((m t).1 : ℂ) * b₁ t‖ + ‖((m t).2 : ℂ) * b₂ t‖ :=
          norm_add_le _ _
      _ = |((m t).1 : ℝ)| * ‖b₁ t‖ + |((m t).2 : ℝ)| * ‖b₂ t‖ := by
          rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_intCast, Complex.norm_intCast]
      _ ≤ K * ‖b₁ t‖ + K * ‖b₂ t‖ :=
          add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      _ ≤ K * cb b₁ b₂ := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hq : qn b₁ b₂ m ≤ ((Fintype.card κ + 1) * (K * cb b₁ b₂)) ^ 2 := by
    unfold qn
    calc ∑ t, ‖pt (b₁ t) (b₂ t) (m t)‖ ^ 2 ≤ ∑ _t : κ, (K * cb b₁ b₂) ^ 2 :=
          sum_le_sum fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _) (ht t) 2
      _ = Fintype.card κ * (K * cb b₁ b₂) ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ((Fintype.card κ : ℝ) + 1) ^ 2 * (K * cb b₁ b₂) ^ 2 := by
          have hk : (Fintype.card κ : ℝ) ≤ ((Fintype.card κ : ℝ) + 1) ^ 2 := by
            nlinarith [(Nat.cast_nonneg (Fintype.card κ) : (0 : ℝ) ≤ Fintype.card κ)]
          exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
      _ = _ := by ring
  have hK0 : (0 : ℝ) ≤ K * cb b₁ b₂ := by positivity
  calc √(qn b₁ b₂ m) ≤ (Fintype.card κ + 1) * (K * cb b₁ b₂) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (Fintype.card κ + 1) * (K * cb b₁ b₂))]
        exact Real.sqrt_le_sqrt hq
    _ ≤ r / 2 := by nlinarith
    _ < r := by linarith

end MBall


/-! ### Characters on `(ℤ²)^κ` and their averages over the balls -/

section MChar

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {b₁ b₂ : κ → ℂ}

/-- The vector `∑_t G_t` with coordinates `m`. -/
noncomputable def gsum (b₁ b₂ : κ → ℂ) (m : κ → ℤ × ℤ) : ℂ := ∑ t, pt (b₁ t) (b₂ t) (m t)

theorem gsum_add (m m' : κ → ℤ × ℤ) : gsum b₁ b₂ (m + m') = gsum b₁ b₂ m + gsum b₁ b₂ m' := by
  simp only [gsum, Pi.add_apply, pt_add, sum_add_distrib]

theorem gsum_single (t₀ : κ) (u : ℤ × ℤ) :
    gsum b₁ b₂ (Pi.single t₀ u) = pt (b₁ t₀) (b₂ t₀) u := by
  unfold gsum
  rw [sum_eq_single t₀ (fun t _ ht ↦ by rw [Pi.single_eq_of_ne ht]; simp [pt])
    (fun h ↦ absurd (mem_univ _) h), Pi.single_eq_same]

theorem gsum_zero : gsum b₁ b₂ 0 = 0 := by simp [gsum, pt]

theorem dot_sum {β : Type*} (S : Finset β) (v : ℂ) (g : β → ℂ) :
    dot v (∑ x ∈ S, g x) = ∑ x ∈ S, dot v (g x) := by
  simp only [dot_eq_re, mul_sum, re_sum]

/-- The character `m ↦ e^{i v · ∑_t G_t}`. -/
noncomputable def mchar (b₁ b₂ : κ → ℂ) (v : ℂ) (m : κ → ℤ × ℤ) : ℂ :=
  exp (I * (dot v (gsum b₁ b₂ m) : ℂ))

theorem norm_mchar (v : ℂ) (m : κ → ℤ × ℤ) : ‖mchar b₁ b₂ v m‖ = 1 := norm_exp_I_mul _

theorem mchar_add (v : ℂ) (m m' : κ → ℤ × ℤ) :
    mchar b₁ b₂ v (m + m') = exp (I * (dot v (gsum b₁ b₂ m') : ℂ)) * mchar b₁ b₂ v m := by
  rw [mchar, mchar, gsum_add, dot_add_right, ← exp_add]; congr 1; push_cast; ring

theorem norm_mball_sum_le (hB : ∀ t, (conj (b₁ t) * b₂ t).im ≠ 0) (e : Dir κ) (v : ℂ) (r : ℝ) :
    ‖exp (I * (dot v (pt (b₁ e.t₀) (b₂ e.t₀) e.u) : ℂ)) - 1‖
      * ‖∑ m ∈ mball b₁ b₂ r, mchar b₁ b₂ v m‖ * (2 * mbox b₁ b₂ r + 1)
      ≤ 2 * #(box (κ := κ) (mbox b₁ b₂ r)) :=
  e.norm_sum_le_box _ (mball_subset_box r)
    (fun x n i hin hx hxn ↦ mball_conv hB r e.s x n i hin hx hxn) _ (norm_mchar v) _
    (fun x ↦ by rw [mchar_add, Dir.s, gsum_single])

/-- **Averages of a nontrivial character over `Ω_r^*` tend to `0`**, with the rate `A/r`. -/
theorem mball_char_tendsto_zero_of_dir (hB : ∀ t, (conj (b₁ t) * b₂ t).im ≠ 0) (e : Dir κ)
    {v : ℂ} (hz : exp (I * (dot v (pt (b₁ e.t₀) (b₂ e.t₀) e.u) : ℂ)) ≠ 1) :
    Tendsto (fun r ↦ (∑ m ∈ mball b₁ b₂ r, mchar b₁ b₂ v m) / (#(mball b₁ b₂ r) : ℂ)) atTop
      (𝓝 0) := by
  have hz0 : 0 < ‖exp (I * (dot v (pt (b₁ e.t₀) (b₂ e.t₀) e.u) : ℂ)) - 1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hn : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨e.t₀⟩
  obtain ⟨p, hp⟩ : ∃ p, 2 * Fintype.card κ = p + 1 := ⟨2 * Fintype.card κ - 1, by omega⟩
  have hC0 : 0 ≤ ∑ t, (‖b₁ t‖ + ‖b₂ t‖) / |(conj (b₁ t) * b₂ t).im| :=
    sum_nonneg fun t _ ↦ by positivity
  have hc0 : 0 < 2 * cb b₁ b₂ * (Fintype.card κ + 1) := by
    have := cb_pos (b₁ := b₁) (b₂ := b₂); positivity
  refine squeeze_zero_norm' (a := fun r : ℝ ↦
      2 * (2 * (∑ t, (‖b₁ t‖ + ‖b₂ t‖) / |(conj (b₁ t) * b₂ t).im|) + 3) ^ p
        * (2 * cb b₁ b₂ * (Fintype.card κ + 1)) ^ (p + 1)
        / ‖exp (I * (dot v (pt (b₁ e.t₀) (b₂ e.t₀) e.u) : ℂ)) - 1‖ / r) ?_
    (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_ge_atTop (max 1 (2 * cb b₁ b₂ * (Fintype.card κ + 1)))] with r hr
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hrc : 2 * cb b₁ b₂ * (Fintype.card κ + 1) ≤ r := (le_max_right _ _).trans hr
  have hr0 : 0 < r := by linarith
  -- the shift estimate
  have hbox := norm_mball_sum_le hB e v r
  rw [card_box, hp] at hbox
  push_cast at hbox
  have hK1 : (0 : ℝ) < 2 * (mbox b₁ b₂ r : ℝ) + 1 := by positivity
  have h1 : ‖exp (I * (dot v (pt (b₁ e.t₀) (b₂ e.t₀) e.u) : ℂ)) - 1‖
      * ‖∑ m ∈ mball b₁ b₂ r, mchar b₁ b₂ v m‖ ≤ 2 * (2 * (mbox b₁ b₂ r : ℝ) + 1) ^ p := by
    rw [pow_succ, ← mul_assoc] at hbox
    exact le_of_mul_le_mul_right hbox hK1
  have h2 : 2 * (mbox b₁ b₂ r : ℝ) + 1
      ≤ (2 * (∑ t, (‖b₁ t‖ + ‖b₂ t‖) / |(conj (b₁ t) * b₂ t).im|) + 3) * r := by
    have := mbox_le hB hr0.le
    nlinarith
  have h3 := pow_le_pow_left₀ hK1.le h2 p
  -- the lower bound for the number of points
  have h4 : (r / (2 * cb b₁ b₂ * (Fintype.card κ + 1))) ^ (p + 1) ≤ #(mball b₁ b₂ r) := by
    have hsub : #(box (κ := κ) ⌊r / (2 * cb b₁ b₂ * (Fintype.card κ + 1))⌋₊)
        ≤ #(mball b₁ b₂ r) := card_le_card (box_subset_mball hB hr0)
    rw [card_box, hp] at hsub
    have hsub' : ((2 * ⌊r / (2 * cb b₁ b₂ * (Fintype.card κ + 1))⌋₊ + 1 : ℕ) : ℝ) ^ (p + 1)
        ≤ #(mball b₁ b₂ r) := by exact_mod_cast hsub
    refine (pow_le_pow_left₀ (by positivity) ?_ (p + 1)).trans hsub'
    have hfl := Nat.lt_floor_add_one (r / (2 * cb b₁ b₂ * (Fintype.card κ + 1)))
    have hge : 1 ≤ r / (2 * cb b₁ b₂ * (Fintype.card κ + 1)) := by
      rw [le_div_iff₀ hc0]; linarith
    push_cast
    linarith
  have hcard : (0 : ℝ) < #(mball b₁ b₂ r) := lt_of_lt_of_le (by positivity) h4
  rw [norm_div, Complex.norm_natCast, div_le_div_iff₀ hcard hr0, div_mul_eq_mul_div,
    le_div_iff₀ hz0]
  calc ‖∑ m ∈ mball b₁ b₂ r, mchar b₁ b₂ v m‖ * r
        * ‖exp (I * (dot v (pt (b₁ e.t₀) (b₂ e.t₀) e.u) : ℂ)) - 1‖
      = (‖exp (I * (dot v (pt (b₁ e.t₀) (b₂ e.t₀) e.u) : ℂ)) - 1‖
        * ‖∑ m ∈ mball b₁ b₂ r, mchar b₁ b₂ v m‖) * r := by ring
    _ ≤ 2 * (2 * (mbox b₁ b₂ r : ℝ) + 1) ^ p * r := mul_le_mul_of_nonneg_right h1 hr0.le
    _ ≤ 2 * ((2 * (∑ t, (‖b₁ t‖ + ‖b₂ t‖) / |(conj (b₁ t) * b₂ t).im|) + 3) * r) ^ p * r := by
        gcongr
    _ = 2 * (2 * (∑ t, (‖b₁ t‖ + ‖b₂ t‖) / |(conj (b₁ t) * b₂ t).im|) + 3) ^ p
          * (2 * cb b₁ b₂ * (Fintype.card κ + 1)) ^ (p + 1)
          * (r / (2 * cb b₁ b₂ * (Fintype.card κ + 1))) ^ (p + 1) := by
        rw [div_pow, mul_pow]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- **Averages of a nontrivial character over `Ω_r^*` tend to `0`.** If `v` is not in the
reciprocal lattice of `(b_{1t₀}, b_{2t₀})` for one `t₀`, the average of `e^{i v · ∑_t G_t}` over
`‖⊕_t G_t‖₂ < r` tends to `0`. -/
theorem mball_char_tendsto_zero (hB : ∀ t, (conj (b₁ t) * b₂ t).im ≠ 0) {t₀ : κ} {v : ℂ}
    (hv : ¬ IsReciprocal (b₁ t₀) (b₂ t₀) v) :
    Tendsto (fun r ↦ (∑ m ∈ mball b₁ b₂ r, mchar b₁ b₂ v m) / (#(mball b₁ b₂ r) : ℂ)) atTop
      (𝓝 0) := by
  rw [isReciprocal_iff, not_and_or] at hv
  rcases hv with h | h
  · exact mball_char_tendsto_zero_of_dir hB (dirFst t₀) (by simpa [dirFst, pt] using h)
  · exact mball_char_tendsto_zero_of_dir hB (dirSnd t₀) (by simpa [dirSnd, pt] using h)

theorem zero_mem_mball (hB : ∀ t, (conj (b₁ t) * b₂ t).im ≠ 0) {r : ℝ} (hr : 0 < r) :
    (0 : κ → ℤ × ℤ) ∈ mball b₁ b₂ r := by
  rw [mem_mball hB]; simpa [qn, pt] using hr

/-- **The trivial character.** If `v` is in all the reciprocal lattices, the average is `1`
for `r > 0`. -/
theorem mball_char_tendsto_one (hB : ∀ t, (conj (b₁ t) * b₂ t).im ≠ 0) {v : ℂ}
    (hv : ∀ t, IsReciprocal (b₁ t) (b₂ t) v) :
    Tendsto (fun r ↦ (∑ m ∈ mball b₁ b₂ r, mchar b₁ b₂ v m) / (#(mball b₁ b₂ r) : ℂ)) atTop
      (𝓝 1) := by
  refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
  have hterm : ∀ m ∈ mball b₁ b₂ r, mchar b₁ b₂ v m = 1 := fun m _ ↦ by
    rw [mchar, exp_I_mul_eq_one_iff, gsum, dot_sum]
    choose k hk using fun t ↦ hv t (m t)
    exact ⟨∑ t, k t, by rw [sum_congr rfl fun t _ ↦ hk t]; push_cast; rw [mul_sum]⟩
  have hcard : (#(mball b₁ b₂ r) : ℂ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨_, zero_mem_mball hB hr⟩).ne'
  beta_reduce
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_one, div_self hcard]

end MChar


/-! ### Trigonometric approximation of the periodic functions -/

namespace TBData

variable {ι A : Type*} [DecidableEq ι] [Fintype ι] [Fintype A] [DecidableEq A]

/-- Reciprocal lattice coordinates: `x ↦ x₀ b_{1j} + x₁ b_{2j}`. -/
noncomputable def rcoord (D : TBData ι A) (j : ι) (x : Fin 2 → ℝ) : ℂ :=
  (x 0 : ℂ) * D.b₁ j + (x 1 : ℂ) * D.b₂ j

theorem rcoord_add_int (D : TBData ι A) (j : ι) (x : Fin 2 → ℝ) (k : Fin 2 → ℤ) :
    D.rcoord j (fun i ↦ x i + (k i : ℝ)) = D.rcoord j x + pt (D.b₁ j) (D.b₂ j) (k 0, k 1) := by
  simp only [rcoord, pt]; push_cast; ring

theorem pt_mem_Λ (D : TBData ι A) (j : ι) (k : ℤ × ℤ) :
    pt (D.b₁ j) (D.b₂ j) k ∈ D.toRModel.Λ j :=
  AddMonoidHom.mem_range.mpr ⟨k, rfl⟩

/-- An `ℛ_j^*`-periodic function as a function on the torus. -/
noncomputable def torusFun (D : TBData ι A) (j : ι) (F : ℂ → ℂ) (z : UnitAddTorus (Fin 2)) : ℂ :=
  F (D.rcoord j fun i ↦ ((AddCircle.equivIco (1 : ℝ) 0 (z i) : Set.Ico (0 : ℝ) (0 + 1)) : ℝ))

theorem torusFun_toTorus (D : TBData ι A) (j : ι) {F : ℂ → ℂ}
    (hper : ∀ q, ∀ G ∈ D.toRModel.Λ j, F (q + G) = F q) (x : Fin 2 → ℝ) :
    D.torusFun j F (toTorus x) = F (D.rcoord j x) := by
  have h : (fun i ↦ ((AddCircle.equivIco (1 : ℝ) 0 (toTorus x i) : Set.Ico (0 : ℝ) (0 + 1)) : ℝ))
      = fun i ↦ x i + ((-⌊x i⌋ : ℤ) : ℝ) := by
    funext i
    rw [toTorus, AddCircle.coe_equivIco_mk_apply, div_one, mul_one, Int.fract]
    push_cast
    ring
  rw [torusFun, h, rcoord_add_int, hper _ _ (D.pt_mem_Λ j _)]

/-- The lift of a continuous `ℛ_j^*`-periodic function to the torus. -/
noncomputable def torusC (D : TBData ι A) (j : ι) {F : ℂ → ℂ} (hF : Continuous F)
    (hper : ∀ q, ∀ G ∈ D.toRModel.Λ j, F (q + G) = F q) : C(UnitAddTorus (Fin 2), ℂ) where
  toFun := D.torusFun j F
  continuous_toFun := by
    rw [← isOpenQuotientMap_toTorus.continuous_comp_iff]
    have h : D.torusFun j F ∘ toTorus = F ∘ D.rcoord j := funext (D.torusFun_toTorus j hper)
    rw [h]
    exact hF.comp (by unfold rcoord; fun_prop)

/-- The coordinates of `q` in the basis `b_{1j}, b_{2j}`. -/
noncomputable def rco (D : TBData ι A) (j : ι) (q : ℂ) : Fin 2 → ℝ :=
  ![dot (D.a₁ j) q / (2 * Real.pi), dot (D.a₂ j) q / (2 * Real.pi)]

theorem rcoord_rco (D : TBData ι A) (j : ι) (q : ℂ) : D.rcoord j (D.rco j q) = q := by
  have hpi := Real.pi_pos
  have h11 : dot (D.a₁ j) (D.b₁ j) = 2 * Real.pi := by rw [dot_comm', D.dual₁₁]
  have h12 : dot (D.a₂ j) (D.b₁ j) = 0 := by rw [dot_comm', D.dual₁₂]
  have h21 : dot (D.a₁ j) (D.b₂ j) = 0 := by rw [dot_comm', D.dual₂₁]
  have h22 : dot (D.a₂ j) (D.b₂ j) = 2 * Real.pi := by rw [dot_comm', D.dual₂₂]
  have key : q - D.rcoord j (D.rco j q) = 0 := by
    refine eq_zero_of_dot_eq_zero (D.hA j) ?_ ?_
    · simp only [rcoord, rco, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [dot_sub_right, dot_add_right, dot_real_mul_right, dot_real_mul_right, h11, h21]
      field_simp
      ring
    · simp only [rcoord, rco, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [dot_sub_right, dot_add_right, dot_real_mul_right, dot_real_mul_right, h12, h22]
      field_simp
      ring
  exact (sub_eq_zero.mp key).symm

/-- The characters of the torus in reciprocal coordinates: `e^{i R·q}`, `R ∈ ℛ_j`. -/
theorem mFourier_toTorus_rcoord (D : TBData ι A) (j : ι) (n : Fin 2 → ℤ) (x : Fin 2 → ℝ) :
    UnitAddTorus.mFourier n (toTorus x)
      = exp (I * (dot (pt (D.a₁ j) (D.a₂ j) (n 0, n 1)) (D.rcoord j x) : ℂ)) := by
  show ∏ i, fourier (n i) (toTorus x i) = _
  rw [Fin.prod_univ_two]
  show fourier (n 0) ((x 0 : ℝ) : UnitAddCircle) * fourier (n 1) ((x 1 : ℝ) : UnitAddCircle) = _
  have h : dot (pt (D.a₁ j) (D.a₂ j) (n 0, n 1)) (D.rcoord j x)
      = 2 * Real.pi * ((n 0 : ℝ) * x 0 + (n 1 : ℝ) * x 1) := by
    rw [rcoord, dot_pt_left, dot_add_right, dot_add_right, dot_real_mul_right, dot_real_mul_right,
      dot_real_mul_right, dot_real_mul_right, dot_comm' (D.a₁ j) (D.b₁ j),
      dot_comm' (D.a₁ j) (D.b₂ j), dot_comm' (D.a₂ j) (D.b₁ j), dot_comm' (D.a₂ j) (D.b₂ j),
      D.dual₁₁, D.dual₁₂, D.dual₂₁, D.dual₂₂]
    ring
  rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add, h]
  congr 1
  push_cast
  ring

/-- The trigonometric monomial `q ↦ e^{i R·q}` for `R = n₁ a_{1j} + n₂ a_{2j}`. -/
noncomputable def trig (D : TBData ι A) (j : ι) (n : Fin 2 → ℤ) (q : ℂ) : ℂ :=
  exp (I * (dot (pt (D.a₁ j) (D.a₂ j) (n 0, n 1)) q : ℂ))

theorem continuous_trig (D : TBData ι A) (j : ι) (n : Fin 2 → ℤ) : Continuous (D.trig j n) := by
  unfold trig dot; fun_prop

/-- **Density of the trigonometric polynomials.** A continuous `ℛ_j^*`-periodic function is a
uniform limit of trigonometric polynomials `∑_R c_R e^{iR·q}`, `R ∈ ℛ_j`. -/
theorem exists_trig_near (D : TBData ι A) (j : ι) {F : ℂ → ℂ} (hF : Continuous F)
    (hper : ∀ q, ∀ G ∈ D.toRModel.Λ j, F (q + G) = F q) {η : ℝ} (hη : 0 < η) :
    ∃ (s : Finset (Fin 2 → ℤ)) (c : (Fin 2 → ℤ) → ℂ),
      ∀ q, ‖F q - ∑ n ∈ s, c n * D.trig j n q‖ < η := by
  have hmem : D.torusC j hF hper
      ∈ (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2)))).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]; trivial
  obtain ⟨P, hP, hd⟩ := Metric.mem_closure_iff.mp hmem η hη
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hP
  refine ⟨c.support, c, fun q ↦ ?_⟩
  have e1 : (D.torusC j hF hper) (toTorus (D.rco j q)) = F q := by
    show D.torusFun j F _ = _
    rw [D.torusFun_toTorus j hper, rcoord_rco]
  have e2 : (c.sum fun n a ↦ a • UnitAddTorus.mFourier n) (toTorus (D.rco j q))
      = ∑ n ∈ c.support, c n * D.trig j n q := by
    rw [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [ContinuousMap.smul_apply, smul_eq_mul, D.mFourier_toTorus_rcoord j, rcoord_rco, trig]
  have h1 := ContinuousMap.norm_coe_le_norm (D.torusC j hF hper - c.sum fun n a ↦ a •
    UnitAddTorus.mFourier n) (toTorus (D.rco j q))
  rw [ContinuousMap.sub_apply, e1, e2] at h1
  rw [dist_eq_norm] at hd
  exact h1.trans_lt hd

end TBData


/-! ### Equidistribution over `Ω_r^*` -/

namespace TBData

variable {ι A : Type*} [DecidableEq ι] [Fintype ι] [Fintype A] [DecidableEq A]

/-- **Assumption 2.3 for the real lattices**: `∑_t R_t = 0` with `R_t ∈ ℛ_t` implies `R_t = 0`. -/
def IncommR (D : TBData ι A) : Prop :=
  ∀ R : ι → ℂ, (∀ t, R t ∈ D.latt t) → ∑ t, R t = 0 → ∀ t, R t = 0

theorem pt_mem_latt (D : TBData ι A) (t : ι) (k : ℤ × ℤ) : pt (D.a₁ t) (D.a₂ t) k ∈ D.latt t :=
  AddMonoidHom.mem_range.mpr ⟨k, rfl⟩

/-- A vector with `v·G ∈ 2πℤ` for all `G ∈ ℛ_t^*` is in `ℛ_t`. -/
theorem mem_latt_of_isReciprocal (D : TBData ι A) (t : ι) {v : ℂ}
    (hv : IsReciprocal (D.b₁ t) (D.b₂ t) v) : v ∈ D.latt t := by
  obtain ⟨k₁, hk₁⟩ := hv (1, 0)
  obtain ⟨k₂, hk₂⟩ := hv (0, 1)
  simp only [pt, Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero, zero_add] at hk₁ hk₂
  have hw : v - pt (D.a₁ t) (D.a₂ t) (k₁, k₂) = 0 := by
    refine eq_zero_of_dot_eq_zero (D.hB t) ?_ ?_
    · rw [dot_comm', dot_sub_left, dot_pt_left, dot_comm' (D.a₁ t) (D.b₁ t),
        dot_comm' (D.a₂ t) (D.b₁ t), D.dual₁₁, D.dual₁₂, hk₁]; ring
    · rw [dot_comm', dot_sub_left, dot_pt_left, dot_comm' (D.a₁ t) (D.b₂ t),
        dot_comm' (D.a₂ t) (D.b₂ t), D.dual₂₁, D.dual₂₂, hk₂]; ring
  rw [sub_eq_zero.mp hw]
  exact D.pt_mem_latt t _

/-- Under `IncommR`, a nonzero `R ∈ ℛ_j` is outside `ℛ_t` for some `t ≠ j`. -/
theorem exists_not_mem_latt (D : TBData ι A) (hR : D.IncommR) [Nontrivial ι] (j : ι) {v : ℂ}
    (hv : v ∈ D.latt j) (hv0 : v ≠ 0) : ∃ t, t ≠ j ∧ v ∉ D.latt t := by
  by_contra h
  push Not at h
  obtain ⟨t, ht⟩ := exists_ne j
  have hmem : ∀ s, (Pi.single j v + Pi.single t (-v) : ι → ℂ) s ∈ D.latt s := fun s ↦ by
    rw [Pi.add_apply]
    refine add_mem ?_ ?_
    · by_cases hs : s = j
      · subst hs; rw [Pi.single_eq_same]; exact hv
      · rw [Pi.single_eq_of_ne hs]; exact zero_mem _
    · by_cases hs : s = t
      · subst hs; rw [Pi.single_eq_same]; exact neg_mem (h s ht)
      · rw [Pi.single_eq_of_ne hs]; exact zero_mem _
  have hsum : ∑ s, (Pi.single j v + Pi.single t (-v) : ι → ℂ) s = 0 := by
    simp only [Pi.add_apply, sum_add_distrib, Finset.sum_pi_single', mem_univ, if_true,
      add_neg_cancel]
  have := hR _ hmem hsum j
  rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne ht.symm, add_zero] at this
  exact hv0 this

/-- The layers other than `j`. -/
abbrev Oth (j : ι) : Type _ := {t // t ≠ j}

theorem hB' (D : TBData ι A) (j : ι) : ∀ t : Oth j, (conj (D.b₁ t.1) * D.b₂ t.1).im ≠ 0 :=
  fun t ↦ D.hB t.1

/-- The coordinates `m = (m_t)_{t ≠ j}` with `‖⊕_{t ≠ j} G_t‖₂ < r`. -/
noncomputable def mb (D : TBData ι A) (j : ι) (r : ℝ) : Finset (Oth j → ℤ × ℤ) :=
  mball (fun t : Oth j ↦ D.b₁ t.1) (fun t ↦ D.b₂ t.1) r

/-- `∑_{t ≠ j} G_t`. -/
noncomputable def gs (D : TBData ι A) (j : ι) (m : Oth j → ℤ × ℤ) : ℂ :=
  gsum (fun t : Oth j ↦ D.b₁ t.1) (fun t ↦ D.b₂ t.1) m

/-- **Averages of the characters over `Ω_r^*`.** -/
theorem tendsto_avg_trig (D : TBData ι A) (hR : D.IncommR) [Nontrivial ι] (j : ι)
    (n : Fin 2 → ℤ) :
    Tendsto (fun r ↦ (∑ m ∈ D.mb j r, D.trig j n (D.gs j m)) / (#(D.mb j r) : ℂ)) atTop
      (𝓝 ((D.recipVol j : ℂ)⁻¹ * ∫ q in cell (D.b₁ j) (D.b₂ j), D.trig j n q)) := by
  have hV : (D.recipVol j : ℂ) ≠ 0 := by exact_mod_cast (abs_pos.mpr (D.hB j)).ne'
  have hI : ∫ q in cell (D.b₁ j) (D.b₂ j), D.trig j n q
      = if (n 0, n 1) = 0 then (D.recipVol j : ℂ) else 0 := by
    rw [← integral_cell_char]
    congr 1
    funext q
    rw [trig, dot_comm']
  by_cases hn : (n 0, n 1) = 0
  · rw [hI, if_pos hn, inv_mul_cancel₀ hV]
    refine mball_char_tendsto_one (D.hB' j) fun t ↦ ?_
    rw [hn, pt_zero]
    exact isReciprocal_zero _ _
  · rw [hI, if_neg hn, mul_zero]
    have hv0 : pt (D.a₁ j) (D.a₂ j) (n 0, n 1) ≠ 0 := fun h ↦
      hn (D.pt_injective j (h.trans (pt_zero _ _).symm))
    obtain ⟨t, ht, hnot⟩ := D.exists_not_mem_latt hR j (D.pt_mem_latt j _) hv0
    exact mball_char_tendsto_zero (D.hB' j) (t₀ := ⟨t, ht⟩)
      fun h ↦ hnot (D.mem_latt_of_isReciprocal t h)

/-- **Equidistribution over `Ω_r^*`.** For a continuous `ℛ_j^*`-periodic `F`, the averages of
`F(∑_{t ≠ j} G_t)` over `‖⊕_{t≠j} G_t‖₂ < r` tend to `|Γ_j^*|⁻¹ ∫_{Γ_j^*} F`. -/
theorem tendsto_avg_periodic (D : TBData ι A) (hR : D.IncommR) [Nontrivial ι] (j : ι)
    {F : ℂ → ℂ} (hF : Continuous F) (hper : ∀ q, ∀ G ∈ D.toRModel.Λ j, F (q + G) = F q) :
    Tendsto (fun r ↦ (∑ m ∈ D.mb j r, F (D.gs j m)) / (#(D.mb j r) : ℂ)) atTop
      (𝓝 ((D.recipVol j : ℂ)⁻¹ * ∫ q in cell (D.b₁ j) (D.b₂ j), F q)) := by
  have hV : 0 < D.recipVol j := abs_pos.mpr (D.hB j)
  refine tendsto_of_uniform_approx _ _ fun η hη ↦ ?_
  obtain ⟨s, c, hc⟩ := D.exists_trig_near j hF hper hη
  obtain ⟨P, hPdef⟩ : ∃ P : ℂ → ℂ, P = fun q ↦ ∑ n ∈ s, c n * D.trig j n q := ⟨_, rfl⟩
  have hc' : ∀ q, ‖F q - P q‖ < η := fun q ↦ by rw [hPdef]; exact hc q
  have hPc : Continuous P := by
    rw [hPdef]; exact continuous_finset_sum _ fun n _ ↦ continuous_const.mul (D.continuous_trig j n)
  refine ⟨fun r ↦ (∑ m ∈ D.mb j r, P (D.gs j m)) / (#(D.mb j r) : ℂ),
    (D.recipVol j : ℂ)⁻¹ * ∫ q in cell (D.b₁ j) (D.b₂ j), P q, fun r ↦ ?_, ?_, ?_⟩
  · rw [← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos #(D.mb j r) with h0 | hpos
    · rw [h0, Nat.cast_zero, div_zero]; exact hη.le
    · rw [div_le_iff₀ (by exact_mod_cast hpos)]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ m ∈ D.mb j r, ‖F (D.gs j m) - P (D.gs j m)‖ ≤ ∑ _m ∈ D.mb j r, η :=
            sum_le_sum fun m _ ↦ (hc' _).le
        _ = η * #(D.mb j r) := by rw [sum_const, nsmul_eq_mul, mul_comm]
  · rw [← mul_sub, ← integral_sub (integrableOn_cell hF _ _) (integrableOn_cell hPc _ _),
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hV.le, inv_mul_le_iff₀ hV]
    have h := norm_setIntegral_le_of_norm_le_const (volume_cell_lt_top (D.b₁ j) (D.b₂ j))
      fun q (_ : q ∈ cell (D.b₁ j) (D.b₂ j)) ↦ (hc' q).le
    rw [volume_real_cell (D.hB j)] at h
    calc ‖∫ q in cell (D.b₁ j) (D.b₂ j), F q - P q‖ ≤ η * D.recipVol j := h
      _ = D.recipVol j * η := mul_comm _ _
  · have hI : ∫ q in cell (D.b₁ j) (D.b₂ j), P q
        = ∑ n ∈ s, c n * ∫ q in cell (D.b₁ j) (D.b₂ j), D.trig j n q := by
      rw [hPdef]
      beta_reduce
      rw [integral_finset_sum (f := fun n q ↦ c n * D.trig j n q) _ fun n _ ↦
        integrableOn_cell (continuous_const.mul (D.continuous_trig j n)) _ _]
      exact sum_congr rfl fun n _ ↦ integral_const_mul _ _
    have hA : ∀ r, (∑ m ∈ D.mb j r, P (D.gs j m)) / (#(D.mb j r) : ℂ)
        = ∑ n ∈ s, c n * ((∑ m ∈ D.mb j r, D.trig j n (D.gs j m)) / (#(D.mb j r) : ℂ)) :=
      fun r ↦ by
        rw [hPdef, sum_comm, sum_div]
        refine sum_congr rfl fun n _ ↦ ?_
        rw [← mul_sum, mul_div_assoc]
    simp_rw [hA]
    rw [hI, mul_sum]
    refine tendsto_finset_sum _ fun n _ ↦ ?_
    rw [mul_left_comm]
    exact (D.tendsto_avg_trig hR j n).const_mul (c n)

end TBData


/-! ### The labels of `Ω_r^*` and the trace `Tr f(Ĥ_0)` -/

namespace TBData

variable {ι A : Type*} [DecidableEq ι] [Fintype ι] [Fintype A] [DecidableEq A]

/-- The components `G_t` of the label with coordinates `m` (and `G_j = 0`). -/
noncomputable def labG (D : TBData ι A) (j : ι) (m : Oth j → ℤ × ℤ) (t : ι) : ℂ :=
  if h : t = j then 0 else pt (D.b₁ t) (D.b₂ t) (m ⟨t, h⟩)

/-- The label `(G, jα) ∈ Ω^*` with coordinates `m`. -/
noncomputable def lab (D : TBData ι A) (j : ι) (α : A) (m : Oth j → ℤ × ℤ) : D.toRModel.Lab :=
  ⟨⟨j, D.labG j m, α⟩, fun t ↦ by
    show D.labG j m t ∈ _
    unfold labG
    split_ifs
    · exact zero_mem _
    · exact D.pt_mem_Λ t _, by simp [labG]⟩

theorem sum_oth {M : Type*} [AddCommMonoid M] (j : ι) (g : ι → M) (hg : g j = 0) :
    ∑ t, g t = ∑ t : Oth j, g t.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun t ↦ t ≠ j) g]
  have h2 : ∑ t : {t // ¬ t ≠ j}, g t.1 = 0 := sum_eq_zero fun t _ ↦ by
    rw [show t.1 = j from not_not.mp t.2, hg]
  rw [h2, add_zero]

theorem labG_oth (D : TBData ι A) (j : ι) (m : Oth j → ℤ × ℤ) (t : Oth j) :
    D.labG j m t.1 = pt (D.b₁ t.1) (D.b₂ t.1) (m t) := by
  simp [labG, t.2]

theorem sum_labG (D : TBData ι A) (j : ι) (m : Oth j → ℤ × ℤ) : ∑ t, D.labG j m t = D.gs j m := by
  rw [sum_oth j _ (by simp [labG]), gs, gsum]
  exact sum_congr rfl fun t _ ↦ D.labG_oth j m t

/-- The labels with coordinates in `mb j r` are exactly the labels of `Ω_r^*`:
`‖⊕_t G_t‖₂ < r`. -/
theorem mem_mb_iff (D : TBData ι A) (j : ι) (r : ℝ) (m : Oth j → ℤ × ℤ) :
    m ∈ D.mb j r ↔ √(∑ t, ‖D.labG j m t‖ ^ 2) < r := by
  rw [mb, mem_mball (D.hB' j), sum_oth j _ (by simp [labG]), qn]
  simp only [labG_oth]

theorem ptb_injective (D : TBData ι A) (t : ι) : Function.Injective (pt (D.b₁ t) (D.b₂ t)) := by
  intro m n h
  have h1 := congrArg (dot (D.a₁ t)) h
  have h2 := congrArg (dot (D.a₂ t)) h
  rw [dot_pt, dot_pt, dot_comm' (D.a₁ t) (D.b₁ t), dot_comm' (D.a₁ t) (D.b₂ t), D.dual₁₁,
    D.dual₂₁] at h1
  rw [dot_pt, dot_pt, dot_comm' (D.a₂ t) (D.b₁ t), dot_comm' (D.a₂ t) (D.b₂ t), D.dual₁₂,
    D.dual₂₂] at h2
  have hpi := Real.pi_pos
  have e1 : (m.1 : ℝ) = n.1 := by nlinarith
  have e2 : (m.2 : ℝ) = n.2 := by nlinarith
  exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)

theorem lab_injective (D : TBData ι A) (j : ι) (α : A) : Function.Injective (D.lab j α) := by
  intro m m' h
  have hG := congrArg (fun x : D.toRModel.Lab ↦ x.1.G) h
  funext t
  have := congrFun hG t.1
  simp only [lab, labG_oth] at this
  exact D.ptb_injective t.1 this

/-- Every label of `Ω^*` is a `lab j α m`. -/
theorem exists_lab (D : TBData ι A) (x : D.toRModel.Lab) :
    ∃ m, x = D.lab x.1.lay x.1.orb m := by
  have hx : ∀ t, ∃ k, pt (D.b₁ t) (D.b₂ t) k = x.1.G t := fun t ↦ AddMonoidHom.mem_range.mp (x.2.1 t)
  choose k hk using hx
  refine ⟨fun t ↦ k t.1, Subtype.ext (Label.ext' rfl (funext fun t ↦ ?_) rfl)⟩
  show x.1.G t = D.labG x.1.lay (fun t ↦ k t.1) t
  unfold labG
  split_ifs with h
  · rw [h]; exact x.2.2
  · exact (hk t).symm

/-! #### Equal numbers of points for rotated layers -/

theorem dot_mul_mul {u : ℂ} (hu : ‖u‖ = 1) (x y : ℂ) : dot (u * x) (u * y) = dot x y := by
  rw [dot_eq_re, dot_eq_re, map_mul,
    show conj u * conj x * (u * y) = (conj u * u) * (conj x * y) by ring, Complex.conj_mul', hu]
  simp

/-- For rotated layers the reciprocal bases are rotated too. -/
theorem b_rot (D : TBData ι A) (hrot : D.Rotated) :
    ∃ (t₀ : ι) (u : ι → ℂ), ∀ t, ‖u t‖ = 1 ∧ D.b₁ t = u t * D.b₁ t₀ ∧ D.b₂ t = u t * D.b₂ t₀ := by
  obtain ⟨t₀, u, hu⟩ := hrot
  refine ⟨t₀, u, fun t ↦ ⟨(hu t).1, ?_, ?_⟩⟩
  · refine (sub_eq_zero.mp (eq_zero_of_dot_eq_zero (D.hA t) ?_ ?_))
    · rw [dot_sub_right, (hu t).2.1, dot_mul_mul (hu t).1, ← (hu t).2.1, dot_comm', D.dual₁₁,
        dot_comm', D.dual₁₁, sub_self]
    · rw [dot_sub_right, (hu t).2.2, dot_mul_mul (hu t).1, ← (hu t).2.2, dot_comm', D.dual₁₂,
        dot_comm', D.dual₁₂, sub_self]
  · refine (sub_eq_zero.mp (eq_zero_of_dot_eq_zero (D.hA t) ?_ ?_))
    · rw [dot_sub_right, (hu t).2.1, dot_mul_mul (hu t).1, ← (hu t).2.1, dot_comm', D.dual₂₁,
        dot_comm', D.dual₂₁, sub_self]
    · rw [dot_sub_right, (hu t).2.2, dot_mul_mul (hu t).1, ← (hu t).2.2, dot_comm', D.dual₂₂,
        dot_comm', D.dual₂₂, sub_self]

theorem card_oth (j : ι) : Fintype.card (Oth j) = Fintype.card ι - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- **Equal numbers of points.** For rotated layers `#Ω_r^*` does not depend on the layer. -/
theorem card_mb_eq (D : TBData ι A) (hrot : D.Rotated) (j j' : ι) (r : ℝ) :
    #(D.mb j r) = #(D.mb j' r) := by
  obtain ⟨t₀, u, hu⟩ := D.b_rot hrot
  have hq : ∀ k (m : Oth k → ℤ × ℤ), qn (fun t : Oth k ↦ D.b₁ t.1) (fun t ↦ D.b₂ t.1) m
      = ∑ t, ‖pt (D.b₁ t₀) (D.b₂ t₀) (m t)‖ ^ 2 := fun k m ↦ by
    unfold qn
    refine sum_congr rfl fun t _ ↦ ?_
    show ‖pt (D.b₁ t.1) (D.b₂ t.1) (m t)‖ ^ 2 = _
    rw [(hu t.1).2.1, (hu t.1).2.2, pt_mul, norm_mul, (hu t.1).1, one_mul]
  let e : Oth j ≃ Oth j' := Fintype.equivOfCardEq (by rw [card_oth, card_oth])
  refine card_nbij' (fun m ↦ m ∘ e.symm) (fun m ↦ m ∘ e) ?_ ?_ ?_ ?_
  · intro m hm
    try simp only [Finset.mem_coe] at hm ⊢
    unfold mb at hm ⊢
    rw [mem_mball (D.hB' j), hq] at hm
    rw [mem_mball (D.hB' j'), hq]
    convert hm using 2
    exact e.symm.sum_comp (fun t ↦ ‖pt (D.b₁ t₀) (D.b₂ t₀) (m t)‖ ^ 2)
  · intro m hm
    try simp only [Finset.mem_coe] at hm ⊢
    unfold mb at hm ⊢
    rw [mem_mball (D.hB' j'), hq] at hm
    rw [mem_mball (D.hB' j), hq]
    convert hm using 2
    exact e.sum_comp (fun t ↦ ‖pt (D.b₁ t₀) (D.b₂ t₀) (m t)‖ ^ 2)
  · intro m _; funext t; simp
  · intro m _; funext t; simp

end TBData


/-! ### Theorem 2.14: `Tr f(Ĥ_0) = 𝒯 f(Ĥ)` -/

namespace TBData

variable {ι A : Type*} [DecidableEq ι] [Fintype ι] [Fintype A] [DecidableEq A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- The average of the diagonal entries `[T]_{(G,jα),(G,jα)}` over `Ω_r^*`. -/
noncomputable def recAvg (D : TBData ι A) (b' : HilbertBasis D.toRModel.Lab ℂ H')
    (T : H' →L[ℂ] H') (r : ℝ) : ℂ :=
  (∑ j, ∑ α, ∑ m ∈ D.mb j r, inner ℂ (b' (D.lab j α m)) (T (b' (D.lab j α m))))
    / (∑ j, ∑ _α : A, (#(D.mb j r) : ℂ))

/-- **Theorem 2.14, `Tr f(Ĥ_0) = 𝒯 f(Ĥ)`.** Let the layers be rotations of one lattice and let
Assumption 2.3 hold for the real lattices. For every `f` continuous on `[-M, M]`, the averages of
the diagonal entries `[f(Ĥ_0)]_{(G,jα),(G,jα)}` over `Ω_r^*` converge, as `r → ∞`, to
`𝒯 f(Ĥ) = ν^* ∑_{jα} ∫_{Γ_j^*} [f(Ĥ_q)]_{(0,jα),(0,jα)} dq`. -/
theorem trace_rec_eq_calT [Nontrivial ι] [Nonempty A] (D : TBData ι A) (R : D.RealData)
    (b' : HilbertBasis D.toRModel.Lab ℂ H') (hR : D.IncommR) (hrot : D.Rotated) (f : ℂ → ℂ)
    (hf : ContinuousOn f ((fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-D.Mtr R) (D.Mtr R))) :
    Tendsto (fun r ↦ D.recAvg b' (cfc f (D.toRModel.Hhat b' 0)) r) atTop
      (𝓝 (D.calT fun j α q ↦ inner ℂ (b' (D.toRModel.zeroLab j α))
        (cfc f (D.toRModel.Hhat b' q) (b' (D.toRModel.zeroLab j α))))) := by
  have hM2 : D.toRModel.CH ≤ D.Mtr R := le_max_right _ _
  have hsp : ∀ q, ContinuousOn f (spectrum ℂ (D.toRModel.Hhat b' q)) := fun q ↦
    hf.mono (spectrum_subset_segment (D.toRModel.isSelfAdjoint_Hhat b' q)
      ((D.toRModel.norm_Hhat_le b' q).trans hM2))
  have hdiag : ∀ j α m,
      inner ℂ (b' (D.lab j α m)) (cfc f (D.toRModel.Hhat b' 0) (b' (D.lab j α m)))
        = inner ℂ (b' (D.toRModel.zeroLab j α))
          (cfc f (D.toRModel.Hhat b' (D.gs j m)) (b' (D.toRModel.zeroLab j α))) := fun j α m ↦ by
    rw [D.toRModel.diag_cfc_eq_zeroLab b' 0 f (hsp 0) (D.lab j α m)]
    show inner ℂ (b' (D.toRModel.zeroLab j α))
      (cfc f (D.toRModel.Hhat b' (0 + ∑ t, D.labG j m t)) (b' (D.toRModel.zeroLab j α))) = _
    rw [zero_add, sum_labG]
  have hcf : ∀ j α, Continuous fun q ↦ inner ℂ (b' (D.toRModel.zeroLab j α))
      (cfc f (D.toRModel.Hhat b' q) (b' (D.toRModel.zeroLab j α))) := fun j α ↦
    D.continuous_diag_cfc R b' hM2 f hf _
  have hper : ∀ j α, ∀ q, ∀ G ∈ D.toRModel.Λ j,
      inner ℂ (b' (D.toRModel.zeroLab j α))
        (cfc f (D.toRModel.Hhat b' (q + G)) (b' (D.toRModel.zeroLab j α)))
      = inner ℂ (b' (D.toRModel.zeroLab j α))
        (cfc f (D.toRModel.Hhat b' q) (b' (D.toRModel.zeroLab j α))) := fun j α q G hG ↦
    D.toRModel.diag_cfc_periodic b' j α G hG q f (hsp q)
  obtain ⟨t₀⟩ := (inferInstance : Nonempty ι)
  have hvol := D.recipVol_eq_of_rotated hrot
  have e : ∀ r, D.recAvg b' (cfc f (D.toRModel.Hhat b' 0)) r
      = (∑ j, ∑ α, (∑ m ∈ D.mb j r, inner ℂ (b' (D.toRModel.zeroLab j α))
            (cfc f (D.toRModel.Hhat b' (D.gs j m)) (b' (D.toRModel.zeroLab j α))))
          / (#(D.mb j r) : ℂ))
        / ((Fintype.card ι : ℂ) * Fintype.card A) := fun r ↦ by
    unfold recAvg
    simp_rw [hdiag]
    exact avg_eq_of_const _ (fun j ↦ (#(D.mb j r) : ℂ)) (#(D.mb t₀ r) : ℂ)
      fun j ↦ by rw [D.card_mb_eq hrot j t₀ r]
  simp_rw [e]
  have hlim := (tendsto_finset_sum univ fun j _ ↦ tendsto_finset_sum univ fun α _ ↦
    D.tendsto_avg_periodic hR j (hcf j α) (hper j α)).div_const
      ((Fintype.card ι : ℂ) * Fintype.card A)
  convert hlim using 2
  have hcv : ∀ j, D.cellVol j = D.recipVol t₀ := fun j ↦ by
    rw [cellVol, volume_real_cell (D.hB j)]; exact hvol j t₀
  have hns : (D.nuStar : ℂ)
      = ((Fintype.card ι : ℂ) * (Fintype.card A * D.recipVol t₀))⁻¹ := by
    unfold nuStar
    simp only [hcv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast; ring
  unfold calT
  rw [hns]
  simp_rw [fun j ↦ hvol j t₀, ← Finset.mul_sum]
  have hV : (D.recipVol t₀ : ℂ) ≠ 0 := by exact_mod_cast (abs_pos.mpr (D.hB t₀)).ne'
  have hι : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hA : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- **Theorem 2.14.** Under Assumption 2.3 (both the real and the reciprocal lattices
incommensurate), for rotated layers and `f` continuous on `[-M, M]`, both traces exist and
`Tr f(H) = 𝒯 f(Ĥ) = Tr f(Ĥ_0)`. -/
theorem trace_eq_calT_eq_trace [Nontrivial ι] [Nonempty A] (D : TBData ι A) (R : D.RealData)
    (b : HilbertBasis (Site ι A) ℂ H) (b' : HilbertBasis D.toRModel.Lab ℂ H')
    (hinc : D.Incomm) (hR : D.IncommR) (hrot : D.Rotated) (f : ℂ → ℂ)
    (hf : ContinuousOn f ((fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-D.Mtr R) (D.Mtr R))) :
    Tendsto (fun r ↦ D.realAvg b (cfc f (D.Hreal R b)) r) atTop
        (𝓝 (D.calT fun j α q ↦ inner ℂ (b' (D.toRModel.zeroLab j α))
          (cfc f (D.toRModel.Hhat b' q) (b' (D.toRModel.zeroLab j α))))) ∧
      Tendsto (fun r ↦ D.recAvg b' (cfc f (D.toRModel.Hhat b' 0)) r) atTop
        (𝓝 (D.calT fun j α q ↦ inner ℂ (b' (D.toRModel.zeroLab j α))
          (cfc f (D.toRModel.Hhat b' q) (b' (D.toRModel.zeroLab j α))))) :=
  ⟨D.trace_real_eq_calT R b b' hinc hrot f hf, D.trace_rec_eq_calT R b' hR hrot f hf⟩

end TBData


/-! ### Lemma 2.1: the ergodic inner product -/

namespace TBData

variable {ι A : Type*} [DecidableEq ι] [Fintype ι] [Fintype A] [DecidableEq A]

theorem trig_add (D : TBData ι A) (j : ι) (n : Fin 2 → ℤ) (q x : ℂ) :
    D.trig j n (q + x) = D.trig j n q * D.trig j n x := by
  rw [trig, trig, trig, dot_add_right, ← exp_add]; push_cast; ring_nf

theorem trig_eq_one (D : TBData ι A) (j : ι) {n : Fin 2 → ℤ} (hn : (n 0, n 1) = 0) (q : ℂ) :
    D.trig j n q = 1 := by
  rw [trig, hn, pt_zero]; simp [dot]

theorem integral_trig (D : TBData ι A) (j : ι) (n : Fin 2 → ℤ) :
    ∫ q in cell (D.b₁ j) (D.b₂ j), D.trig j n q
      = if (n 0, n 1) = 0 then (D.recipVol j : ℂ) else 0 := by
  rw [← integral_cell_char]
  congr 1
  funext q
  rw [trig, dot_comm']

theorem integral_trig_shift (D : TBData ι A) (j : ι) (n : Fin 2 → ℤ) (q : ℂ) :
    ∫ x in cell (D.b₁ j) (D.b₂ j), D.trig j n (q + x)
      = ∫ x in cell (D.b₁ j) (D.b₂ j), D.trig j n x := by
  simp_rw [D.trig_add j n q]
  rw [integral_const_mul, integral_trig]
  split_ifs with h
  · rw [D.trig_eq_one j h, one_mul]
  · rw [mul_zero]

/-- **Translation invariance** of the cell integral of a continuous `ℛ_j^*`-periodic function. -/
theorem integral_cell_shift (D : TBData ι A) (j : ι) {F : ℂ → ℂ} (hF : Continuous F)
    (hper : ∀ q, ∀ G ∈ D.toRModel.Λ j, F (q + G) = F q) (q : ℂ) :
    ∫ x in cell (D.b₁ j) (D.b₂ j), F (q + x) = ∫ x in cell (D.b₁ j) (D.b₂ j), F x := by
  have hV : 0 < D.recipVol j := abs_pos.mpr (D.hB j)
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨s, c, hc⟩ := D.exists_trig_near j hF hper (η := ε / (2 * D.recipVol j)) (by positivity)
  obtain ⟨P, hPdef⟩ : ∃ P : ℂ → ℂ, P = fun q ↦ ∑ n ∈ s, c n * D.trig j n q := ⟨_, rfl⟩
  have hc' : ∀ q, ‖F q - P q‖ < ε / (2 * D.recipVol j) := fun q ↦ by rw [hPdef]; exact hc q
  have hPc : Continuous P := by
    rw [hPdef]; exact continuous_finset_sum _ fun n _ ↦ continuous_const.mul (D.continuous_trig j n)
  have hsh : Continuous fun x : ℂ ↦ q + x := continuous_const.add continuous_id
  have hPshift : ∫ x in cell (D.b₁ j) (D.b₂ j), P (q + x)
      = ∫ x in cell (D.b₁ j) (D.b₂ j), P x := by
    rw [hPdef]
    beta_reduce
    rw [integral_finset_sum (f := fun n x ↦ c n * D.trig j n (q + x)) _ fun n _ ↦
        integrableOn_cell (continuous_const.mul ((D.continuous_trig j n).comp hsh)) _ _,
      integral_finset_sum (f := fun n x ↦ c n * D.trig j n x) _ fun n _ ↦
        integrableOn_cell (continuous_const.mul (D.continuous_trig j n)) _ _]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [integral_const_mul, integral_const_mul, integral_trig_shift]
  have hb : ∀ G : ℂ → ℂ, (∀ x, ‖G x‖ ≤ ε / (2 * D.recipVol j)) →
      ‖∫ x in cell (D.b₁ j) (D.b₂ j), G x‖ ≤ ε / 2 := fun G hG ↦ by
    have h := norm_setIntegral_le_of_norm_le_const (volume_cell_lt_top (D.b₁ j) (D.b₂ j))
      fun x (_ : x ∈ cell (D.b₁ j) (D.b₂ j)) ↦ hG x
    rw [volume_real_cell (D.hB j)] at h
    calc _ ≤ ε / (2 * D.recipVol j) * D.recipVol j := h
      _ = ε / 2 := by field_simp
  have h1 := hb (fun x ↦ F (q + x) - P (q + x)) fun x ↦ (hc' (q + x)).le
  have h2 := hb (fun x ↦ P x - F x) fun x ↦ by rw [norm_sub_rev]; exact (hc' x).le
  rw [integral_sub (f := fun x ↦ F (q + x)) (g := fun x ↦ P (q + x))
    (integrableOn_cell (hF.comp hsh) _ _) (integrableOn_cell (hPc.comp hsh) _ _)] at h1
  rw [integral_sub (f := P) (g := F) (integrableOn_cell hPc _ _) (integrableOn_cell hF _ _)] at h2
  calc ‖(∫ x in cell (D.b₁ j) (D.b₂ j), F (q + x)) - ∫ x in cell (D.b₁ j) (D.b₂ j), F x‖
      = ‖((∫ x in cell (D.b₁ j) (D.b₂ j), F (q + x)) - ∫ x in cell (D.b₁ j) (D.b₂ j), P (q + x))
          + ((∫ x in cell (D.b₁ j) (D.b₂ j), P x) - ∫ x in cell (D.b₁ j) (D.b₂ j), F x)‖ := by
        rw [hPshift]; ring_nf
    _ ≤ ε / 2 + ε / 2 := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = 0 + ε := by ring

/-- Every point is a reciprocal lattice translate of a point of the cell. -/
theorem exists_sub_mem_cell (D : TBData ι A) (j : ι) (q : ℂ) :
    ∃ k : ℤ × ℤ, q - pt (D.b₁ j) (D.b₂ j) k ∈ cell (D.b₁ j) (D.b₂ j) := by
  refine ⟨(⌊D.rco j q 0⌋, ⌊D.rco j q 1⌋), ?_⟩
  have h := D.rcoord_add_int j (D.rco j q) (fun i ↦ -⌊D.rco j q i⌋)
  rw [rcoord_rco] at h
  refine ⟨(Int.fract (D.rco j q 0), Int.fract (D.rco j q 1)),
    Set.mk_mem_prod ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  have hneg : pt (D.b₁ j) (D.b₂ j) (-⌊D.rco j q 0⌋, -⌊D.rco j q 1⌋)
      = -pt (D.b₁ j) (D.b₂ j) (⌊D.rco j q 0⌋, ⌊D.rco j q 1⌋) := by
    simp only [pt]; push_cast; ring
  rw [sub_eq_add_neg, ← hneg, ← h]
  simp only [rcoord, Int.fract]
  push_cast
  ring

/-- A continuous nonnegative `ℛ_j^*`-periodic function with zero cell integral vanishes. -/
theorem eq_zero_of_integral_cell (D : TBData ι A) (j : ι) {g : ℂ → ℝ} (hg : Continuous g)
    (hg0 : ∀ q, 0 ≤ g q) (hper : ∀ q, ∀ G ∈ D.toRModel.Λ j, g (q + G) = g q)
    (hint : ∫ q in cell (D.b₁ j) (D.b₂ j), g q = 0) (q : ℂ) : g q = 0 := by
  have hgi : IntegrableOn g (cell (D.b₁ j) (D.b₂ j)) :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 _)).mono_set
      (cell_subset_ball _ _)
  have hS : volume (Function.support g ∩ cell (D.b₁ j) (D.b₂ j)) = 0 := by
    have h := setIntegral_pos_iff_support_of_nonneg_ae (μ := volume)
      (s := cell (D.b₁ j) (D.b₂ j)) (Filter.Eventually.of_forall hg0) hgi
    rw [hint, lt_self_iff_false, false_iff, not_lt, nonpos_iff_eq_zero] at h
    exact h
  have hsub : Function.support g ⊆ ⋃ k : ℤ × ℤ,
      (fun x ↦ -pt (D.b₁ j) (D.b₂ j) k + x) ⁻¹' (Function.support g ∩ cell (D.b₁ j) (D.b₂ j)) := by
    intro x hx
    obtain ⟨k, hk⟩ := D.exists_sub_mem_cell j x
    refine Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩
    · show g (-pt (D.b₁ j) (D.b₂ j) k + x) ≠ 0
      rw [neg_add_eq_sub, ← hper (x - pt (D.b₁ j) (D.b₂ j) k) _ (D.pt_mem_Λ j k), sub_add_cancel]
      exact hx
    · show -pt (D.b₁ j) (D.b₂ j) k + x ∈ cell (D.b₁ j) (D.b₂ j)
      rwa [neg_add_eq_sub]
  have hall : volume (Function.support g) = 0 :=
    measure_mono_null hsub (measure_iUnion_null fun k ↦ by rw [measure_preimage_add]; exact hS)
  by_contra hq
  exact (hg.isOpen_support.measure_pos volume ⟨q, hq⟩).ne' hall

/-- The unfolding `(𝓔_{jq} ψ)_{(G,jα)} = ψ_{jα}(q + ∑_t G_t)`, in the coordinates of `G`. -/
noncomputable def unfold (D : TBData ι A) (j : ι) (q : ℂ) (ψ : A → ℂ → ℂ) (α : A)
    (m : Oth j → ℤ × ℤ) : ℂ :=
  ψ α (q + D.gs j m)

/-- The averages `|Ω_{jr}^*|⁻¹ ∑_{(G,jα) ∈ Ω_{jr}^*} \overline{x_{(G,jα)}} y_{(G,jα)}`. -/
noncomputable def ergAvg (D : TBData ι A) (j : ι) (x y : A → (Oth j → ℤ × ℤ) → ℂ) (r : ℝ) : ℂ :=
  (∑ α, ∑ m ∈ D.mb j r, conj (x α m) * y α m) / ((Fintype.card A : ℂ) * #(D.mb j r))

/-- The ergodic inner product `(x, y)_{j,erg}`: the limit of `ergAvg`. -/
noncomputable def ergInner (D : TBData ι A) (j : ι) (x y : A → (Oth j → ℤ × ℤ) → ℂ) : ℂ :=
  limUnder atTop (D.ergAvg j x y)

/-- The inner product of `χ_j^a`: `∑_α ∫_{Γ_j^*} \overline{ψ_{jα}} φ_{jα}`. -/
noncomputable def chiInner (D : TBData ι A) (j : ι) (ψ φ : A → ℂ → ℂ) : ℂ :=
  ∑ α, ∫ q in cell (D.b₁ j) (D.b₂ j), conj (ψ α q) * φ α q

/-- `ψ` is continuous and quasi-periodic, `ψ_{jα}(q + G) = e^{-iG·τ_{jα}} ψ_{jα}(q)` for
`G ∈ ℛ_j^*` (the extension of an element of `χ_j^a` to `ℝ²`; the Bloch transform
`∑_R e^{-iq·(R+τ_{jα})} ψ_{(R,jα)}` has this property). -/
def IsPer (D : TBData ι A) (j : ι) (ψ : A → ℂ → ℂ) : Prop :=
  (∀ α, Continuous (ψ α)) ∧
    ∀ α q, ∀ G ∈ D.toRModel.Λ j, ψ α (q + G) = exp (-(I * (dot G (D.τ j α) : ℂ))) * ψ α q

theorem norm_exp_neg_I_mul (t : ℝ) : ‖exp (-(I * (t : ℂ)))‖ = 1 := by
  rw [show -(I * (t : ℂ)) = I * ((-t : ℝ) : ℂ) by push_cast; ring]
  exact norm_exp_I_mul _

theorem conj_exp_neg_mul (t : ℝ) : conj (exp (-(I * (t : ℂ)))) * exp (-(I * (t : ℂ))) = 1 := by
  rw [Complex.conj_mul', norm_exp_neg_I_mul]; simp

/-- **Lemma 2.1, the limit.** The averages defining `(𝓔_{jq}ψ, 𝓔_{jq}φ)_{j,erg}` converge to
`(|𝒜_j| |Γ_j^*|)⁻¹ (ψ, φ)_{χ_j^a}`. -/
theorem tendsto_ergAvg (D : TBData ι A) (hR : D.IncommR) [Nontrivial ι] [Nonempty A] (j : ι)
    (q : ℂ) {ψ φ : A → ℂ → ℂ} (hψ : D.IsPer j ψ) (hφ : D.IsPer j φ) :
    Tendsto (D.ergAvg j (D.unfold j q ψ) (D.unfold j q φ)) atTop
      (𝓝 (((Fintype.card A : ℂ) * D.recipVol j)⁻¹ * D.chiInner j ψ φ)) := by
  have hG : ∀ α, Continuous fun x ↦ conj (ψ α x) * φ α x := fun α ↦
    (continuous_conj.comp (hψ.1 α)).mul (hφ.1 α)
  have hGp : ∀ α x, ∀ G ∈ D.toRModel.Λ j,
      conj (ψ α (x + G)) * φ α (x + G) = conj (ψ α x) * φ α x := fun α x G hG' ↦ by
    rw [hψ.2 α x G hG', hφ.2 α x G hG', map_mul,
      show conj (exp (-(I * (dot G (D.τ j α) : ℂ)))) * conj (ψ α x)
          * (exp (-(I * (dot G (D.τ j α) : ℂ))) * φ α x)
        = (conj (exp (-(I * (dot G (D.τ j α) : ℂ)))) * exp (-(I * (dot G (D.τ j α) : ℂ))))
          * (conj (ψ α x) * φ α x) by ring, conj_exp_neg_mul, one_mul]
  have hsh : Continuous fun x : ℂ ↦ q + x := continuous_const.add continuous_id
  have hF : ∀ α, Continuous fun x ↦ conj (ψ α (q + x)) * φ α (q + x) := fun α ↦
    (hG α).comp hsh
  have hFp : ∀ α x, ∀ G ∈ D.toRModel.Λ j,
      conj (ψ α (q + (x + G))) * φ α (q + (x + G)) = conj (ψ α (q + x)) * φ α (q + x) :=
    fun α x G hG' ↦ by rw [← add_assoc]; exact hGp α (q + x) G hG'
  have hA : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hlim := (tendsto_finset_sum univ fun α _ ↦
    D.tendsto_avg_periodic hR j (hF α) (hFp α)).div_const (Fintype.card A : ℂ)
  have e : ∀ r, D.ergAvg j (D.unfold j q ψ) (D.unfold j q φ) r
      = (∑ α, (∑ m ∈ D.mb j r, conj (ψ α (q + D.gs j m)) * φ α (q + D.gs j m))
          / (#(D.mb j r) : ℂ)) / (Fintype.card A : ℂ) := fun r ↦ by
    unfold ergAvg unfold
    rw [← sum_div, div_div, mul_comm]
  refine (hlim.congr fun r ↦ (e r).symm).trans (le_of_eq ?_)
  congr 1
  simp_rw [D.integral_cell_shift j (hG _) (hGp _) q]
  unfold chiInner
  rw [Finset.mul_sum, Finset.sum_div]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [mul_inv, div_eq_mul_inv]
  ring

/-- **Lemma 2.1, the relation.** `(𝓔_{jq}ψ, 𝓔_{jq}φ)_{j,erg} = (|𝒜_j| |Γ_j^*|)⁻¹ (ψ, φ)_{χ_j^a}`. -/
theorem ergInner_unfold (D : TBData ι A) (hR : D.IncommR) [Nontrivial ι] [Nonempty A] (j : ι)
    (q : ℂ) {ψ φ : A → ℂ → ℂ} (hψ : D.IsPer j ψ) (hφ : D.IsPer j φ) :
    D.ergInner j (D.unfold j q ψ) (D.unfold j q φ)
      = ((Fintype.card A : ℂ) * D.recipVol j)⁻¹ * D.chiInner j ψ φ :=
  (D.tendsto_ergAvg hR j q hψ hφ).limUnder_eq

theorem isPer_lin (D : TBData ι A) (j : ι) {φ χ : A → ℂ → ℂ} (hφ : D.IsPer j φ)
    (hχ : D.IsPer j χ) (a : ℂ) : D.IsPer j fun α x ↦ a * φ α x + χ α x :=
  ⟨fun α ↦ (continuous_const.mul (hφ.1 α)).add (hχ.1 α), fun α q G hG ↦ by
    show a * φ α (q + G) + χ α (q + G)
      = exp (-(I * (dot G (D.τ j α) : ℂ))) * (a * φ α q + χ α q)
    rw [hφ.2 α q G hG, hχ.2 α q G hG]; ring⟩

/-- **Lemma 2.1: conjugate symmetry.** -/
theorem ergInner_conj (D : TBData ι A) (hR : D.IncommR) [Nontrivial ι] [Nonempty A] (j : ι)
    (q : ℂ) {ψ φ : A → ℂ → ℂ} (hψ : D.IsPer j ψ) (hφ : D.IsPer j φ) :
    D.ergInner j (D.unfold j q φ) (D.unfold j q ψ)
      = conj (D.ergInner j (D.unfold j q ψ) (D.unfold j q φ)) := by
  rw [D.ergInner_unfold hR j q hφ hψ, D.ergInner_unfold hR j q hψ hφ, map_mul, map_inv₀,
    map_mul, Complex.conj_natCast, Complex.conj_ofReal]
  congr 1
  unfold chiInner
  rw [map_sum]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [← integral_conj]
  congr 1
  funext x
  rw [map_mul, Complex.conj_conj, mul_comm]

/-- **Lemma 2.1: linearity in the second argument.** -/
theorem ergInner_lin (D : TBData ι A) (hR : D.IncommR) [Nontrivial ι] [Nonempty A] (j : ι)
    (q : ℂ) {ψ φ χ : A → ℂ → ℂ} (hψ : D.IsPer j ψ) (hφ : D.IsPer j φ) (hχ : D.IsPer j χ)
    (a : ℂ) :
    D.ergInner j (D.unfold j q ψ) (D.unfold j q fun α x ↦ a * φ α x + χ α x)
      = a * D.ergInner j (D.unfold j q ψ) (D.unfold j q φ)
        + D.ergInner j (D.unfold j q ψ) (D.unfold j q χ) := by
  rw [D.ergInner_unfold hR j q hψ (D.isPer_lin j hφ hχ a), D.ergInner_unfold hR j q hψ hφ,
    D.ergInner_unfold hR j q hψ hχ]
  have h : D.chiInner j ψ (fun α x ↦ a * φ α x + χ α x)
      = a * D.chiInner j ψ φ + D.chiInner j ψ χ := by
    unfold chiInner
    rw [Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun α _ ↦ ?_
    have h1 : Continuous fun x ↦ a * (conj (ψ α x) * φ α x) :=
      continuous_const.mul ((continuous_conj.comp (hψ.1 α)).mul (hφ.1 α))
    have h2 : Continuous fun x ↦ conj (ψ α x) * χ α x :=
      (continuous_conj.comp (hψ.1 α)).mul (hχ.1 α)
    rw [← integral_const_mul, ← integral_add (integrableOn_cell h1 _ _) (integrableOn_cell h2 _ _)]
    congr 1
    funext x
    ring
  rw [h]
  ring

theorem chiInner_self (D : TBData ι A) (j : ι) (ψ : A → ℂ → ℂ) :
    D.chiInner j ψ ψ = ((∑ α, ∫ q in cell (D.b₁ j) (D.b₂ j), ‖ψ α q‖ ^ 2 : ℝ) : ℂ) := by
  unfold chiInner
  push_cast
  refine sum_congr rfl fun α _ ↦ ?_
  rw [← integral_complex_ofReal]
  congr 1
  funext x
  rw [Complex.conj_mul']
  push_cast
  ring

open ComplexOrder in
/-- **Lemma 2.1: positivity.** -/
theorem ergInner_self_nonneg (D : TBData ι A) (hR : D.IncommR) [Nontrivial ι] [Nonempty A]
    (j : ι) (q : ℂ) {ψ : A → ℂ → ℂ} (hψ : D.IsPer j ψ) :
    0 ≤ D.ergInner j (D.unfold j q ψ) (D.unfold j q ψ) := by
  rw [D.ergInner_unfold hR j q hψ hψ, D.chiInner_self j ψ]
  have hV : 0 < D.recipVol j := abs_pos.mpr (D.hB j)
  have h : (0 : ℝ) ≤ ((Fintype.card A : ℝ) * D.recipVol j)⁻¹
      * ∑ α, ∫ q in cell (D.b₁ j) (D.b₂ j), ‖ψ α q‖ ^ 2 :=
    mul_nonneg (by positivity) (sum_nonneg fun α _ ↦ integral_nonneg fun q ↦ sq_nonneg _)
  have e : ((Fintype.card A : ℂ) * D.recipVol j)⁻¹
      * (((∑ α, ∫ q in cell (D.b₁ j) (D.b₂ j), ‖ψ α q‖ ^ 2 : ℝ)) : ℂ)
      = ((((Fintype.card A : ℝ) * D.recipVol j)⁻¹
          * ∑ α, ∫ q in cell (D.b₁ j) (D.b₂ j), ‖ψ α q‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  exact_mod_cast h

/-- **Lemma 2.1: definiteness.** `(𝓔_{jq}ψ, 𝓔_{jq}ψ)_{j,erg} = 0` implies `𝓔_{jq}ψ = 0`. -/
theorem unfold_eq_zero_of_ergInner (D : TBData ι A) (hR : D.IncommR) [Nontrivial ι]
    [Nonempty A] (j : ι) (q : ℂ) {ψ : A → ℂ → ℂ} (hψ : D.IsPer j ψ)
    (h0 : D.ergInner j (D.unfold j q ψ) (D.unfold j q ψ) = 0) : D.unfold j q ψ = 0 := by
  rw [D.ergInner_unfold hR j q hψ hψ, D.chiInner_self j ψ] at h0
  have hV : 0 < D.recipVol j := abs_pos.mpr (D.hB j)
  have hA : ((Fintype.card A : ℂ) * D.recipVol j)⁻¹ ≠ 0 := by
    have : (0 : ℝ) < Fintype.card A * D.recipVol j := by
      have := Fintype.card_pos (α := A); positivity
    exact inv_ne_zero (by exact_mod_cast this.ne')
  have hs : (∑ α, ∫ q in cell (D.b₁ j) (D.b₂ j), ‖ψ α q‖ ^ 2) = 0 := by
    have := (mul_eq_zero.mp h0).resolve_left hA
    exact_mod_cast this
  have hnn : ∀ α ∈ univ, 0 ≤ ∫ q in cell (D.b₁ j) (D.b₂ j), ‖ψ α q‖ ^ 2 := fun α _ ↦
    integral_nonneg fun q ↦ sq_nonneg _
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hs
  funext α m
  have hg : Continuous fun x ↦ ‖ψ α x‖ ^ 2 := ((hψ.1 α).norm).pow 2
  have := D.eq_zero_of_integral_cell j hg (fun x ↦ sq_nonneg _)
    (fun x G hG ↦ by rw [hψ.2 α x G hG, norm_mul, norm_exp_neg_I_mul, one_mul])
    (hz α (mem_univ α)) (q + D.gs j m)
  simpa [unfold] using this

end TBData


/-! ### Corollary 2.1 -/

namespace TBData

variable {ι A : Type*} [DecidableEq ι] [Fintype ι] [Fintype A] [DecidableEq A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- The diagonal entries of a self-adjoint operator are real. -/
theorem conj_inner_self_adjoint {S : H' →L[ℂ] H'} (hS : IsSelfAdjoint S) (v : H') :
    conj (inner ℂ v (S v)) = inner ℂ v (S v) := by
  rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, hS.star_eq]

/-- `𝒯 g` is real when the integrands are real. -/
theorem conj_calT (D : TBData ι A) {g : ι → A → ℂ → ℂ} (hg : ∀ j α q, conj (g j α q) = g j α q) :
    conj (D.calT g) = D.calT g := by
  unfold calT
  rw [map_mul, Complex.conj_ofReal, map_sum]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [← integral_conj]
  simp_rw [hg j α]

/-- **Corollary 2.1.** Under Assumption 2.3, for rotated layers and `ε > 0`, for every `E ∈ ℝ`
the real space DoS `𝒟_ε(E) = Tr δ_ε(E - H)` and the reciprocal space DoS
`𝒟̂_ε(E) = Tr δ_ε(E - Ĥ_0)` exist and equal `𝒯 δ_ε(E - Ĥ)`, which is real. -/
theorem dos_eq_calT [Nontrivial ι] [Nonempty A] (D : TBData ι A) (R : D.RealData)
    (b : HilbertBasis (Site ι A) ℂ H) (b' : HilbertBasis D.toRModel.Lab ℂ H')
    (hinc : D.Incomm) (hR : D.IncommR) (hrot : D.Rotated) {ε : ℝ} (hε : 0 < ε) (E : ℝ) :
    Tendsto (fun r ↦ D.realAvg b (cfc (fun x : ℝ ↦ gauss ε (E - x)) (D.Hreal R b)) r) atTop
        (𝓝 (D.calT fun j α q ↦ D.diagGauss b' j α ε E q)) ∧
      Tendsto (fun r ↦ D.recAvg b' (cfc (fun x : ℝ ↦ gauss ε (E - x)) (D.toRModel.Hhat b' 0)) r)
        atTop (𝓝 (D.calT fun j α q ↦ D.diagGauss b' j α ε E q)) ∧
      (D.calT fun j α q ↦ D.diagGauss b' j α ε E q).im = 0 := by
  have hgc : Continuous fun z : ℂ ↦ ((gauss ε (E - z.re) : ℝ) : ℂ) := by
    have : Continuous fun x : ℝ ↦ gauss ε x := by unfold gauss; fun_prop
    exact Complex.continuous_ofReal.comp
      (this.comp (continuous_const.sub Complex.continuous_re))
  have hconvH : ∀ q, cfc (fun x : ℝ ↦ gauss ε (E - x)) (D.toRModel.Hhat b' q)
      = cfc (fun z : ℂ ↦ ((gauss ε (E - z.re) : ℝ) : ℂ)) (D.toRModel.Hhat b' q) := fun q ↦
    cfc_real_eq_complex (fun x : ℝ ↦ gauss ε (E - x)) (D.toRModel.isSelfAdjoint_Hhat b' q)
  have hconvR : cfc (fun x : ℝ ↦ gauss ε (E - x)) (D.Hreal R b)
      = cfc (fun z : ℂ ↦ ((gauss ε (E - z.re) : ℝ) : ℂ)) (D.Hreal R b) :=
    cfc_real_eq_complex (fun x : ℝ ↦ gauss ε (E - x)) (D.isSelfAdjoint_Hreal R b)
  have hdg : (fun j α q ↦ D.diagGauss b' j α ε E q)
      = fun j α q ↦ inner ℂ (b' (D.toRModel.zeroLab j α))
          (cfc (fun z : ℂ ↦ ((gauss ε (E - z.re) : ℝ) : ℂ)) (D.toRModel.Hhat b' q)
            (b' (D.toRModel.zeroLab j α))) := by
    funext j α q
    unfold diagGauss
    rw [hconvH q]
  obtain ⟨h1, h2⟩ := D.trace_eq_calT_eq_trace R b b' hinc hR hrot _ hgc.continuousOn
  refine ⟨?_, ?_, ?_⟩
  · rw [hdg, hconvR]; exact h1
  · rw [hdg, hconvH 0]; exact h2
  · rw [← Complex.conj_eq_iff_im]
    refine D.conj_calT fun j α q ↦ ?_
    unfold diagGauss
    exact conj_inner_self_adjoint (cfc_predicate _ _) _

end TBData

end DosProofs
