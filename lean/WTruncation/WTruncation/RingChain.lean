import WTruncation.Compression

/-!
# Steps 6 and 7 for operators on a Hilbert space

`D` (intralayer part) and `V` (interlayer part) are bounded self-adjoint operators on a Hilbert
space `ℋ`, `‖V‖ ≤ h`, and `P 0, …, P n` are orthogonal projections onto the rings.

* `IsRings P n D V η E`: the rings are pairwise orthogonal self-adjoint idempotents, `D` commutes
  with them, `V` joins only neighbouring rings, and on the rings `1, …, n` the operator `D` has no
  spectrum at distance less than `η` from `E` (in the form `‖(E - D) ψ‖ ≥ η ‖ψ‖`).
* `isChain_of_rings`: for `z = t ± i ε` with `|E - t| ≤ ρ`, the rings form a chain for
  `z - (D + V)` in the sense of `IsChain`, with gap `η - ρ - h` (Step 4 (ii)) and the resolvents
  of the compressions to the rings `m, …, n`.
* `step6_resolvent`, `step7_resolvent`: the bounds of Steps 6 and 7 for the resolvents.
* `sandwich_gauss_bound`: the contour bound with the constants of the addendum,
  `‖P (δ_ε(E - a₁) - δ_ε(E - a₂)) P‖ ≤ (e^{1/2} / π) Gp + (4 e^{1/2} / π) ε⁻¹ exp(-a² / (2 ε²))`.
* `step6_function`, `step7_function`: the bounds of Steps 6 and 7 for `δ_ε(E - ·)`.
-/

namespace WTruncation

open Complex Finset

section Algebra

variable {A : Type*} [CStarAlgebra A]

/-- The contour bound with the constants of the addendum. -/
theorem sandwich_gauss_bound {a₁ a₂ p : A} (h₁ : IsSelfAdjoint a₁) (h₂ : IsSelfAdjoint a₂)
    (hp : ‖p‖ ≤ 1) {ε a E η M Gp : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (haη : a ≤ η)
    (hεη : 2 * ε ≤ η) (hM₁ : ‖a₁‖ ≤ M) (hM₂ : ‖a₂‖ ≤ M) (hGp : 0 ≤ Gp)
    (hplus : ∀ t y : ℝ, |y| = ε → |E - t| < a →
      ‖sandwich p (res a₁ (t + y * I) - res a₂ (t + y * I))‖ ≤ Gp) :
    ‖sandwich p (cfc (gaussC ε E) a₁ - cfc (gaussC ε E) a₂)‖
      ≤ Real.exp (1 / 2) / Real.pi * Gp
        + 4 * Real.exp (1 / 2) / Real.pi * (1 / ε) * Real.exp (-(a ^ 2) / (2 * ε ^ 2)) := by
  have := h₁.isStarNormal
  have := h₂.isStarNormal
  have hη : 0 < η := by linarith
  have hM : 0 ≤ M := (norm_nonneg a₁).trans hM₁
  set L : ℝ := M + η + |E| with hL
  have hE := abs_nonneg E
  have hL₁ : ‖a₁‖ < L := by rw [hL]; linarith
  have hL₂ : ‖a₂‖ < L := by rw [hL]; linarith
  have hsw : ∀ X : A, ‖sandwich p X‖ ≤ ‖X‖ := by
    intro X
    rw [sandwich_apply]
    calc ‖p * (X * p)‖ ≤ ‖p‖ * (‖X‖ * ‖p‖) :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * (‖X‖ * 1) := mul_le_mul hp (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = ‖X‖ := by ring
  have hminus : ∀ t y : ℝ, |y| = ε →
      ‖sandwich p (res a₁ (t + y * I) - res a₂ (t + y * I))‖ ≤ 2 / ε := by
    intro t y hy
    have r1 := norm_res_le a₁ hε (z := (t : ℂ) + y * I)
      (fun s hs ↦ hy ▸ le_norm_sub_of_im h₁ t y hs)
    have r2 := norm_res_le a₂ hε (z := (t : ℂ) + y * I)
      (fun s hs ↦ hy ▸ le_norm_sub_of_im h₂ t y hs)
    have := (hsw _).trans (norm_sub_le (res a₁ (t + y * I)) (res a₂ (t + y * I)))
    rw [show (2 : ℝ) / ε = 1 / ε + 1 / ε by ring]
    linarith
  have hvert : ∀ t y : ℝ, |t| = L → |y| ≤ ε →
      ‖sandwich p (res a₁ (t + y * I) - res a₂ (t + y * I))‖ ≤ 2 / η := by
    intro t y ht _
    have r1 := norm_res_le a₁ hη (z := (t : ℂ) + y * I) (fun s hs ↦ by
      have := le_norm_sub_of_re h₁ t y hs
      rw [ht, hL] at this
      linarith)
    have r2 := norm_res_le a₂ hη (z := (t : ℂ) + y * I) (fun s hs ↦ by
      have := le_norm_sub_of_re h₂ t y hs
      rw [ht, hL] at this
      linarith)
    have := (hsw _).trans (norm_sub_le (res a₁ (t + y * I)) (res a₂ (t + y * I)))
    rw [show (2 : ℝ) / η = 1 / η + 1 / η by ring]
    linarith
  have hcb := contour_bound (sandwich p) h₁ h₂ hε ha hL₁ hL₂ hGp hplus hminus hvert
  -- the Gaussian on the vertical sides
  have hLE : η ≤ L - |E| := by rw [hL]; linarith
  have hd1 : delta ε (E - L)
      ≤ 1 / (ε * √(2 * Real.pi)) * Real.exp (-(η ^ 2) / (2 * ε ^ 2)) := by
    refine delta_le_of_le hε hη.le (hLE.trans ?_)
    have := abs_sub_abs_le_abs_sub L E
    rw [abs_sub_comm L E] at this
    have hLpos : |L| = L := abs_of_nonneg (by rw [hL]; linarith)
    linarith
  have hd2 : delta ε (E + L)
      ≤ 1 / (ε * √(2 * Real.pi)) * Real.exp (-(η ^ 2) / (2 * ε ^ 2)) := by
    refine delta_le_of_le hε hη.le (hLE.trans ?_)
    have := abs_sub_abs_le_abs_sub L (-E)
    rw [sub_neg_eq_add, abs_neg, add_comm L E] at this
    have hLpos : |L| = L := abs_of_nonneg (by rw [hL]; linarith)
    linarith
  have hexp : Real.exp (-(η ^ 2) / (2 * ε ^ 2)) ≤ Real.exp (-(a ^ 2) / (2 * ε ^ 2)) := by
    rw [Real.exp_le_exp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : a ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ ha haη 2
    linarith
  have hc0 : 1 / (ε * √(2 * Real.pi)) ≤ 1 / ε := by
    apply one_div_le_one_div_of_le hε
    have h1 : (1 : ℝ) ≤ √(2 * Real.pi) := by
      rw [Real.one_le_sqrt]
      linarith [Real.two_le_pi]
    nlinarith
  set ea : ℝ := Real.exp (-(a ^ 2) / (2 * ε ^ 2)) with hea
  have hea0 : 0 ≤ ea := (Real.exp_pos _).le
  have he0 : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have hsum : delta ε (E - L) + delta ε (E + L) ≤ 2 * (1 / ε * ea) := by
    have h1 : 1 / (ε * √(2 * Real.pi)) * Real.exp (-(η ^ 2) / (2 * ε ^ 2)) ≤ 1 / ε * ea :=
      mul_le_mul hc0 hexp (Real.exp_pos _).le (by positivity)
    linarith
  have hfac : 2 * ε * Real.exp (1 / 2) * (2 / η) ≤ 2 * Real.exp (1 / 2) := by
    have h1 : 2 * ε * (2 / η) ≤ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hη]
      linarith
    nlinarith
  have hv : 2 * ε * Real.exp (1 / 2) * (2 / η) * (delta ε (E - L) + delta ε (E + L))
      ≤ 2 * Real.exp (1 / 2) * (2 * (1 / ε * ea)) :=
    mul_le_mul hfac hsum (add_nonneg (delta_nonneg hε _) (delta_nonneg hε _)) (by positivity)
  have hπ : 0 < Real.pi := Real.pi_pos
  have e3 : Real.exp (1 / 2) / Real.pi * Gp + 4 * Real.exp (1 / 2) / Real.pi * (1 / ε) * ea
      = (2 * Real.exp (1 / 2) * Gp + 8 * Real.exp (1 / 2) * (1 / ε) * ea) / (2 * Real.pi) := by
    field_simp
    ring
  rw [e3, le_div_iff₀ (by positivity)]
  have hmul : 2 * Real.exp (1 / 2) * (Gp + 2 / ε * ea)
      = 2 * Real.exp (1 / 2) * Gp + 4 * Real.exp (1 / 2) * (1 / ε) * ea := by ring
  linarith

end Algebra

section Hilbert

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- The rings: pairwise orthogonal projections `P i`, the operator `D` commutes with them, `V`
joins only neighbouring rings among `P 0, …, P n`, and `D` has the gap `η` about `E` on the rings
`1, …, n`. -/
structure IsRings (P : ℕ → ℋ →L[ℂ] ℋ) (n : ℕ) (D V : ℋ →L[ℂ] ℋ) (η E : ℝ) : Prop where
  sa : ∀ i, IsSelfAdjoint (P i)
  orth : IsOrthIdem P
  comm : ∀ i, P i * D = D * P i
  band : ∀ i j, i + 1 < j → j ≤ n → P i * V * P j = 0 ∧ P j * V * P i = 0
  gap : ∀ ψ : ℋ, seg P 1 (n + 1) ψ = ψ → η * ‖ψ‖ ≤ ‖(E : ℂ) • ψ - D ψ‖

variable {P : ℕ → ℋ →L[ℂ] ℋ} {n : ℕ} {D V : ℋ →L[ℂ] ℋ} {η E h ε ρ : ℝ}

theorem blk_isSelfAdjoint (hsa : ∀ i, IsSelfAdjoint (P i)) (s : Finset ℕ) :
    IsSelfAdjoint (blk P s) :=
  isSelfAdjoint_sum s fun i _ ↦ hsa i

omit [CompleteSpace ℋ] in
theorem blk_comm (hcomm : ∀ i, P i * D = D * P i) (s : Finset ℕ) : blk P s * D = D * blk P s := by
  rw [blk, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hcomm i

omit [CompleteSpace ℋ] in
theorem seg_mul_seg (hP : IsOrthIdem P) {lo m hi : ℕ} (h1 : lo ≤ m) (h2 : m ≤ hi) :
    seg P lo hi * seg P m hi = seg P m hi := by
  rw [← seg_add_seg (P := P) h1 h2, add_mul,
    blk_mul_blk_of_disjoint hP (Finset.Ico_disjoint_Ico_consecutive lo m hi), zero_add,
    blk_idem hP]

theorem compression_isSelfAdjoint {Q H : ℋ →L[ℂ] ℋ} (hQ : IsSelfAdjoint Q)
    (hH : IsSelfAdjoint H) : IsSelfAdjoint (Q * H * Q) := by
  rw [isSelfAdjoint_iff, star_mul, star_mul, hQ.star_eq, hH.star_eq, mul_assoc]

theorem norm_compression_le {Q H : ℋ →L[ℂ] ℋ} (hQ : ‖Q‖ ≤ 1) : ‖Q * H * Q‖ ≤ ‖H‖ := by
  calc ‖Q * H * Q‖ ≤ ‖Q‖ * ‖H‖ * ‖Q‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖H‖ * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hQ (norm_nonneg _)) hQ
        (norm_nonneg _) (by positivity)
    _ = ‖H‖ := by ring

omit [CompleteSpace ℋ] in
/-- A block of `z - (D + V)` between `p` and `x` with `p x = 0`, where `p` commutes with `D`. -/
theorem offdiag_block_left {p x : ℋ →L[ℂ] ℋ} (z : ℂ) (hpD : p * D = D * p) (hpx : p * x = 0) :
    p * (algebraMap ℂ (ℋ →L[ℂ] ℋ) z - (D + V)) * x = -(p * V * x) := by
  calc p * (algebraMap ℂ (ℋ →L[ℂ] ℋ) z - (D + V)) * x
      = p * algebraMap ℂ (ℋ →L[ℂ] ℋ) z * x - p * D * x - p * V * x := by noncomm_ring
    _ = algebraMap ℂ (ℋ →L[ℂ] ℋ) z * (p * x) - D * (p * x) - p * V * x := by
        rw [← Algebra.commutes z p, hpD]
        simp only [mul_assoc]
    _ = -(p * V * x) := by rw [hpx, mul_zero, mul_zero, sub_zero, zero_sub]

omit [CompleteSpace ℋ] in
theorem offdiag_block_right {p x : ℋ →L[ℂ] ℋ} (z : ℂ) (hpD : p * D = D * p) (hxp : x * p = 0) :
    x * (algebraMap ℂ (ℋ →L[ℂ] ℋ) z - (D + V)) * p = -(x * V * p) := by
  calc x * (algebraMap ℂ (ℋ →L[ℂ] ℋ) z - (D + V)) * p
      = x * (algebraMap ℂ (ℋ →L[ℂ] ℋ) z * p) - x * (D * p) - x * V * p := by noncomm_ring
    _ = x * p * algebraMap ℂ (ℋ →L[ℂ] ℋ) z - x * p * D - x * V * p := by
        rw [Algebra.commutes z p, ← hpD]
        simp only [mul_assoc]
    _ = -(x * V * p) := by rw [hxp, zero_mul, zero_mul, sub_zero, zero_sub]

theorem norm_three_le {p V x : ℋ →L[ℂ] ℋ} (hp : ‖p‖ ≤ 1) (hx : ‖x‖ ≤ 1) (hVh : ‖V‖ ≤ h) :
    ‖-(p * V * x)‖ ≤ h := by
  rw [norm_neg]
  calc ‖p * V * x‖ ≤ ‖p‖ * ‖V‖ * ‖x‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * h * 1 := mul_le_mul (mul_le_mul hp hVh (norm_nonneg _) zero_le_one) hx
        (norm_nonneg _) (by have := (norm_nonneg V).trans hVh; positivity)
    _ = h := by ring

/-- For `z = t ± i ε` with `|E - t| ≤ ρ` the rings form a chain for `z - (D + V)`, with gap
`η - ρ - h`. -/
theorem isChain_of_rings (hR : IsRings P n D V η E) (hD : IsSelfAdjoint D)
    (hV : IsSelfAdjoint V) (hVh : ‖V‖ ≤ h) (hε : 0 < ε) (hg : 0 < η - ρ - h) {t y : ℝ}
    (hy : |y| = ε) (ht : |E - t| ≤ ρ) :
    IsChain P (algebraMap ℂ (ℋ →L[ℂ] ℋ) ((t : ℂ) + y * I) - (D + V))
      (fun m ↦ res (seg P m (n + 1) * (D + V) * seg P m (n + 1)) ((t : ℂ) + y * I)
        * seg P m (n + 1)) n h (η - ρ - h) (1 / ε) := by
  have hH : IsSelfAdjoint (D + V) := hD.add hV
  have hzim : ((t : ℂ) + y * I).im ≠ 0 := by
    have : ((t : ℂ) + y * I).im = y := by simp
    rw [this]
    intro h0
    rw [h0, abs_zero] at hy
    linarith
  have hTsa : ∀ m, IsSelfAdjoint (seg P m (n + 1)) := fun m ↦ blk_isSelfAdjoint hR.sa _
  have hTT : ∀ m, seg P m (n + 1) * seg P m (n + 1) = seg P m (n + 1) := fun m ↦ blk_idem hR.orth
  have hBsa : ∀ m, IsSelfAdjoint (seg P m (n + 1) * (D + V) * seg P m (n + 1)) := fun m ↦
    compression_isSelfAdjoint (hTsa m) hH
  have hTB : ∀ m, seg P m (n + 1) * (seg P m (n + 1) * (D + V) * seg P m (n + 1))
      = seg P m (n + 1) * (D + V) * seg P m (n + 1) * seg P m (n + 1) := by
    intro m
    rw [mul_assoc (seg P m (n + 1) * (D + V)), hTT, ← mul_assoc, ← mul_assoc, hTT]
  have hPn : ∀ i, ‖P i‖ ≤ 1 := fun i ↦ IsStarProjection.norm_le (P i) ⟨hR.orth.idem i, hR.sa i⟩
  refine ⟨hR.orth, ?_, ?_, hg, fun i _ ↦ hPn i, ?_, ?_, ?_⟩
  · intro i j hij hjn
    have hne : i ≠ j := by omega
    obtain ⟨b1, b2⟩ := hR.band i j hij hjn
    constructor
    · rw [offdiag_block_left _ (hR.comm i) (hR.orth.orth i j hne), b1, neg_zero]
    · rw [offdiag_block_right _ (hR.comm i) (hR.orth.orth j i (Ne.symm hne)), b2, neg_zero]
  · intro m _
    have := (hBsa m).isStarNormal
    refine isCornerInv_res (ne_of_im_ne_zero (hBsa m) hzim) (hTT m) (hTB m) ?_
    rw [mul_assoc (seg P m (n + 1) * (D + V)), hTT]
  · intro m hm1 hmn
    refine norm_res_mul_le (hBsa m) (hTsa m) (hTT m) (hTB m) hzim hg fun ψ hψ ↦ ?_
    have hgap : ∀ φ : ℋ, seg P m (n + 1) φ = φ → (η - ρ) * ‖φ‖ ≤ ‖(t : ℂ) • φ - D φ‖ := by
      intro φ hφ
      have h1 : seg P 1 (n + 1) φ = φ := by
        have := congrArg (fun T : ℋ →L[ℂ] ℋ ↦ T φ)
          (seg_mul_seg hR.orth hm1 (by omega : m ≤ n + 1))
        simp only [mul_apply_eq_comp, hφ] at this
        exact this
      have h2 := hR.gap φ h1
      have e : (t : ℂ) • φ - D φ = ((E : ℂ) • φ - D φ) - ((E : ℂ) - t) • φ := by
        rw [sub_smul]
        abel
      have h3 := norm_sub_norm_le ((E : ℂ) • φ - D φ) (((E : ℂ) - t) • φ)
      have h4 : ‖((E : ℂ) - t) • φ‖ = |E - t| * ‖φ‖ := by
        rw [norm_smul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h5 : |E - t| * ‖φ‖ ≤ ρ * ‖φ‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      rw [e]
      linarith
    have h1 := compression_lower_bound (hTsa m) (hTT m) (blk_comm hR.comm _) hVh t hgap ψ hψ
    have h2 := norm_real_le (hBsa m) t y ψ
    linarith
  · have := (hBsa 0).isStarNormal
    have r1 := norm_res_le (seg P 0 (n + 1) * (D + V) * seg P 0 (n + 1)) hε
      (z := (t : ℂ) + y * I) (fun s hs ↦ hy ▸ le_norm_sub_of_im (hBsa 0) t y hs)
    have hT1 : ‖seg P 0 (n + 1)‖ ≤ 1 := IsStarProjection.norm_le _ ⟨hTT 0, hTsa 0⟩
    calc _ ≤ ‖res (seg P 0 (n + 1) * (D + V) * seg P 0 (n + 1)) ((t : ℂ) + y * I)‖
            * ‖seg P 0 (n + 1)‖ := norm_mul_le _ _
      _ ≤ 1 / ε * 1 := mul_le_mul r1 hT1 (norm_nonneg _) (by positivity)
      _ = 1 / ε := mul_one _
  · intro i _
    constructor
    · rw [offdiag_block_left _ (hR.comm i) (hR.orth.orth i (i + 1) (by omega))]
      exact norm_three_le (hPn i) (hPn (i + 1)) hVh
    · rw [offdiag_block_right _ (hR.comm i) (hR.orth.orth (i + 1) i (by omega))]
      exact norm_three_le (hPn (i + 1)) (hPn i) hVh

/-- **Step 6** for the resolvents. `T = seg P 0 (n + 1)` is the projection onto the window, and
only ring `n` is joined to the labels outside the window. -/
theorem step6_resolvent (hR : IsRings P n D V η E) (hD : IsSelfAdjoint D)
    (hV : IsSelfAdjoint V) (hVh : ‖V‖ ≤ h) (hε : 0 < ε) (hg : 0 < η - ρ - h)
    (hout : ∀ i < n, P i * V * (1 - seg P 0 (n + 1)) = 0 ∧ (1 - seg P 0 (n + 1)) * V * P i = 0)
    {t y : ℝ} (hy : |y| = ε) (ht : |E - t| ≤ ρ) {k : ℕ} (hk : k ≤ n) :
    ‖sandwich (P k) (res (D + V) ((t : ℂ) + y * I)
        - res (seg P 0 (n + 1) * (D + V) * seg P 0 (n + 1)) ((t : ℂ) + y * I))‖
      ≤ (1 / ε) ^ 2 * (1 / ε) * h ^ 2 * (h / (η - ρ - h)) ^ (2 * (n - k)) := by
  have hc := isChain_of_rings hR hD hV hVh hε hg hy ht
  have hH : IsSelfAdjoint (D + V) := hD.add hV
  have := hH.isStarNormal
  have hzim : ((t : ℂ) + y * I).im ≠ 0 := by
    have : ((t : ℂ) + y * I).im = y := by simp
    rw [this]
    intro h0
    rw [h0, abs_zero] at hy
    linarith
  have hz := ne_of_im_ne_zero hH hzim
  have hTsa : IsSelfAdjoint (seg P 0 (n + 1)) := blk_isSelfAdjoint hR.sa _
  have hTT : seg P 0 (n + 1) * seg P 0 (n + 1) = seg P 0 (n + 1) := blk_idem hR.orth
  have hmem : ∀ {i : ℕ}, i ≤ n → i ∈ Finset.Ico 0 (n + 1) := fun hi ↦
    Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
  have hinf : (1 - seg P 0 (n + 1)) * (1 - seg P 0 (n + 1)) = 1 - seg P 0 (n + 1) := by
    calc (1 - seg P 0 (n + 1)) * (1 - seg P 0 (n + 1))
        = 1 - seg P 0 (n + 1) - seg P 0 (n + 1) + seg P 0 (n + 1) * seg P 0 (n + 1) := by
          noncomm_ring
      _ = 1 - seg P 0 (n + 1) := by rw [hTT]; abel
  have hPinf : ∀ i ≤ n, P i * (1 - seg P 0 (n + 1)) = 0 ∧ (1 - seg P 0 (n + 1)) * P i = 0 := by
    intro i hi
    constructor
    · rw [mul_sub, mul_one, P_mul_blk hR.orth (hmem hi), sub_self]
    · rw [sub_mul, one_mul, blk_mul_P hR.orth (hmem hi), sub_self]
  have hPn : ∀ i, ‖P i‖ ≤ 1 := fun i ↦ IsStarProjection.norm_le (P i) ⟨hR.orth.idem i, hR.sa i⟩
  have hinf1 : ‖1 - seg P 0 (n + 1)‖ ≤ 1 :=
    IsStarProjection.norm_le _ ⟨hinf, (IsSelfAdjoint.one _).sub hTsa⟩
  have hRinv : IsCornerInv (seg P 0 (n + 1) + (1 - seg P 0 (n + 1)))
      (algebraMap ℂ (ℋ →L[ℂ] ℋ) ((t : ℂ) + y * I) - (D + V)) (res (D + V) ((t : ℂ) + y * I)) := by
    rw [add_sub_cancel]
    exact ⟨one_mul _, mul_one _, by rw [one_mul, mul_one]; exact res_mul_sub _ hz,
      by rw [one_mul, mul_one]; exact sub_mul_res _ hz⟩
  have hnR : ‖res (D + V) ((t : ℂ) + y * I)‖ ≤ 1 / ε :=
    norm_res_le (D + V) hε (fun s hs ↦ hy ▸ le_norm_sub_of_im hH t y hs)
  have hb := hc.step6_bound hinf hPinf
    (fun i hi ↦ ⟨by rw [offdiag_block_left _ (hR.comm i) (hPinf i hi.le).1, (hout i hi).1,
        neg_zero],
      by rw [offdiag_block_right _ (hR.comm i) (hPinf i hi.le).2, (hout i hi).2, neg_zero]⟩)
    hRinv hinf1 hnR
    ⟨by rw [offdiag_block_left _ (hR.comm n) (hPinf n le_rfl).1]
        exact norm_three_le (hPn n) hinf1 hVh,
      by rw [offdiag_block_right _ (hR.comm n) (hPinf n le_rfl).2]
         exact norm_three_le hinf1 (hPn n) hVh⟩ hk
  have e : sandwich (P k) (res (D + V) ((t : ℂ) + y * I)
        - res (seg P 0 (n + 1) * (D + V) * seg P 0 (n + 1)) ((t : ℂ) + y * I))
      = P k * res (D + V) ((t : ℂ) + y * I) * P k
        - P k * (res (seg P 0 (n + 1) * (D + V) * seg P 0 (n + 1)) ((t : ℂ) + y * I)
          * seg P 0 (n + 1)) * P k := by
    rw [sandwich_apply, mul_assoc (P k) (_ * seg P 0 (n + 1)) (P k),
      mul_assoc _ (seg P 0 (n + 1)) (P k), blk_mul_P hR.orth (hmem hk)]
    noncomm_ring
  rw [e]
  exact hb

/-- **Step 7** for the resolvents: removing the core. -/
theorem step7_resolvent (hR : IsRings P n D V η E) (hD : IsSelfAdjoint D)
    (hV : IsSelfAdjoint V) (hVh : ‖V‖ ≤ h) (hε : 0 < ε) (hg : 0 < η - ρ - h) {t y : ℝ}
    (hy : |y| = ε) (ht : |E - t| ≤ ρ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    ‖sandwich (P k) (res (seg P 0 (n + 1) * (D + V) * seg P 0 (n + 1)) ((t : ℂ) + y * I)
        - res (seg P 1 (n + 1) * (D + V) * seg P 1 (n + 1)) ((t : ℂ) + y * I))‖
      ≤ 1 / ε * h ^ 2 * (1 / (η - ρ - h)) ^ 2 * (h / (η - ρ - h)) ^ (2 * (k - 1)) := by
  have hc := isChain_of_rings hR hD hV hVh hε hg hy ht
  have hb := hc.step7_bound hk1 hk
  have hmem : ∀ m, m ≤ k → k ∈ Finset.Ico m (n + 1) := fun m hm ↦
    Finset.mem_Ico.mpr ⟨hm, by omega⟩
  have e : sandwich (P k) (res (seg P 0 (n + 1) * (D + V) * seg P 0 (n + 1)) ((t : ℂ) + y * I)
        - res (seg P 1 (n + 1) * (D + V) * seg P 1 (n + 1)) ((t : ℂ) + y * I))
      = P k * (res (seg P 0 (n + 1) * (D + V) * seg P 0 (n + 1)) ((t : ℂ) + y * I)
          * seg P 0 (n + 1)) * P k
        - P k * (res (seg P 1 (n + 1) * (D + V) * seg P 1 (n + 1)) ((t : ℂ) + y * I)
          * seg P 1 (n + 1)) * P k := by
    rw [sandwich_apply, mul_assoc (P k) (_ * seg P 0 (n + 1)) (P k),
      mul_assoc _ (seg P 0 (n + 1)) (P k), blk_mul_P hR.orth (hmem 0 (Nat.zero_le k)),
      mul_assoc (P k) (_ * seg P 1 (n + 1)) (P k),
      mul_assoc _ (seg P 1 (n + 1)) (P k), blk_mul_P hR.orth (hmem 1 hk1)]
    noncomm_ring
  rw [e]
  exact hb

/-- **Step 6** for `δ_ε(E - ·)`: the full operator against its compression to the window. -/
theorem step6_function (hR : IsRings P n D V η E) (hD : IsSelfAdjoint D)
    (hV : IsSelfAdjoint V) (hVh : ‖V‖ ≤ h) (hε : 0 < ε) (hρ : 0 ≤ ρ) (hg : 0 < η - ρ - h)
    (hεη : 2 * ε ≤ η)
    (hout : ∀ i < n, P i * V * (1 - seg P 0 (n + 1)) = 0 ∧ (1 - seg P 0 (n + 1)) * V * P i = 0)
    {k : ℕ} (hk : k ≤ n) :
    ‖sandwich (P k) (cfc (gaussC ε E) (D + V)
        - cfc (gaussC ε E) (seg P 0 (n + 1) * (D + V) * seg P 0 (n + 1)))‖
      ≤ Real.exp (1 / 2) / Real.pi
          * ((1 / ε) ^ 2 * (1 / ε) * h ^ 2 * (h / (η - ρ - h)) ^ (2 * (n - k)))
        + 4 * Real.exp (1 / 2) / Real.pi * (1 / ε) * Real.exp (-(ρ ^ 2) / (2 * ε ^ 2)) := by
  have hH : IsSelfAdjoint (D + V) := hD.add hV
  have hh : 0 ≤ h := (norm_nonneg V).trans hVh
  have hTsa : IsSelfAdjoint (seg P 0 (n + 1)) := blk_isSelfAdjoint hR.sa _
  have hT1 : ‖seg P 0 (n + 1)‖ ≤ 1 := IsStarProjection.norm_le _ ⟨blk_idem hR.orth, hTsa⟩
  refine sandwich_gauss_bound hH (compression_isSelfAdjoint hTsa hH)
    (IsStarProjection.norm_le (P k) ⟨hR.orth.idem k, hR.sa k⟩) hε hρ (by linarith) hεη le_rfl
    (norm_compression_le hT1) (by positivity) fun t y hy ht ↦ ?_
  exact step6_resolvent hR hD hV hVh hε hg hout hy ht.le hk

/-- **Step 7** for `δ_ε(E - ·)`: the compression to the rings `0, …, n` on a ring `k ≥ 1`. -/
theorem step7_function (hR : IsRings P n D V η E) (hD : IsSelfAdjoint D)
    (hV : IsSelfAdjoint V) (hVh : ‖V‖ ≤ h) (hε : 0 < ε) (hρ : 0 ≤ ρ) (hg : 0 < η - ρ - h)
    (hεη : 2 * ε ≤ η) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    ‖sandwich (P k) (cfc (gaussC ε E) (seg P 0 (n + 1) * (D + V) * seg P 0 (n + 1)))‖
      ≤ 1 / (ε * √(2 * Real.pi)) * Real.exp (-((η - h) ^ 2) / (2 * ε ^ 2))
        + (Real.exp (1 / 2) / Real.pi
            * (1 / ε * h ^ 2 * (1 / (η - ρ - h)) ^ 2 * (h / (η - ρ - h)) ^ (2 * (k - 1)))
          + 4 * Real.exp (1 / 2) / Real.pi * (1 / ε) * Real.exp (-(ρ ^ 2) / (2 * ε ^ 2))) := by
  have hH : IsSelfAdjoint (D + V) := hD.add hV
  have hh : 0 ≤ h := (norm_nonneg V).trans hVh
  have hTsa : ∀ m, IsSelfAdjoint (seg P m (n + 1)) := fun m ↦ blk_isSelfAdjoint hR.sa _
  have hTT : ∀ m, seg P m (n + 1) * seg P m (n + 1) = seg P m (n + 1) := fun m ↦ blk_idem hR.orth
  have hT1 : ∀ m, ‖seg P m (n + 1)‖ ≤ 1 := fun m ↦ IsStarProjection.norm_le _ ⟨hTT m, hTsa m⟩
  have hPk : ‖P k‖ ≤ 1 := IsStarProjection.norm_le (P k) ⟨hR.orth.idem k, hR.sa k⟩
  have hB1 := compression_isSelfAdjoint (hTsa 1) hH
  -- the difference of the two compressions
  have d1 := sandwich_gauss_bound (compression_isSelfAdjoint (hTsa 0) hH) hB1 hPk hε hρ
    (by linarith) hεη (norm_compression_le (hT1 0)) (norm_compression_le (hT1 1))
    (Gp := 1 / ε * h ^ 2 * (1 / (η - ρ - h)) ^ 2 * (h / (η - ρ - h)) ^ (2 * (k - 1)))
    (by positivity) (E := E)
    (fun t y hy ht ↦ step7_resolvent hR hD hV hVh hε hg hy ht.le hk1 hk)
  -- the compression to the rings `1, …, n`: Step 4 (i)
  have hg1 : 0 < η - h := by linarith
  have d2 := norm_compression_gaussC_le hB1 (hTsa 1) (hTT 1)
    (by rw [← mul_assoc, ← mul_assoc, hTT 1]) (by rw [mul_assoc, hTT 1]) hε hg1 E
    (fun ψ hψ ↦ compression_lower_bound (hTsa 1) (hTT 1) (blk_comm hR.comm _) hVh E hR.gap ψ hψ)
  have hmem : k ∈ Finset.Ico 1 (n + 1) := Finset.mem_Ico.mpr ⟨hk1, by omega⟩
  have d3 : ‖sandwich (P k) (cfc (gaussC ε E) (seg P 1 (n + 1) * (D + V) * seg P 1 (n + 1)))‖
      ≤ 1 / (ε * √(2 * Real.pi)) * Real.exp (-((η - h) ^ 2) / (2 * ε ^ 2)) := by
    have e : sandwich (P k) (cfc (gaussC ε E) (seg P 1 (n + 1) * (D + V) * seg P 1 (n + 1)))
        = P k * (seg P 1 (n + 1) * (cfc (gaussC ε E)
            (seg P 1 (n + 1) * (D + V) * seg P 1 (n + 1)) * seg P 1 (n + 1))) * P k := by
      rw [sandwich_apply]
      calc P k * (cfc (gaussC ε E) (seg P 1 (n + 1) * (D + V) * seg P 1 (n + 1)) * P k)
          = P k * seg P 1 (n + 1) * cfc (gaussC ε E) (seg P 1 (n + 1) * (D + V) * seg P 1 (n + 1))
              * (seg P 1 (n + 1) * P k) := by
            rw [P_mul_blk hR.orth hmem, blk_mul_P hR.orth hmem, mul_assoc (P k)]
        _ = _ := by simp only [mul_assoc]
    rw [e]
    calc _ ≤ ‖P k‖ * ‖seg P 1 (n + 1) * (cfc (gaussC ε E)
            (seg P 1 (n + 1) * (D + V) * seg P 1 (n + 1)) * seg P 1 (n + 1))‖ * ‖P k‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖seg P 1 (n + 1) * (cfc (gaussC ε E)
            (seg P 1 (n + 1) * (D + V) * seg P 1 (n + 1)) * seg P 1 (n + 1))‖ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hPk (norm_nonneg _)) hPk (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
      _ ≤ _ := d2
  have e : sandwich (P k) (cfc (gaussC ε E) (seg P 0 (n + 1) * (D + V) * seg P 0 (n + 1)))
      = sandwich (P k) (cfc (gaussC ε E) (seg P 1 (n + 1) * (D + V) * seg P 1 (n + 1)))
        + sandwich (P k) (cfc (gaussC ε E) (seg P 0 (n + 1) * (D + V) * seg P 0 (n + 1))
          - cfc (gaussC ε E) (seg P 1 (n + 1) * (D + V) * seg P 1 (n + 1))) := by
    rw [map_sub]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add d3 d1)

end Hilbert

end WTruncation
