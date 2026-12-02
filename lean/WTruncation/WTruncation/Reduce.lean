import Mathlib.Algebra.Order.Floor.Ring
import WTruncation.Eisenstein

/-!
# Reduction to the reciprocal unit cell (Lemma S2.4)

The reciprocal lattice of layer `j` is `B (ℤ + ℤ ω)` for a complex number `B ≠ 0` (the first
column of the matrix `B_j`; the second column is `B ω`).

* `coord w` are the real coordinates `(x₁, x₂)` with `w = x₁ + x₂ ω`, so that `coord (x / B)` is
  the manuscript's `B_j⁻¹ x`.
* `red B x = x - B ⌊B⁻¹ x⌋` is the manuscript's `[x]_j`.
* `Kpt B = B (2 + ω) / 3` and `Kpt' B = B (1 + 2 ω) / 3` are the points `K_j`, `K_j'`, with
  coordinates `(2/3, 1/3)` and `(1/3, 2/3)`.
* `reduce_iff` (Lemma S2.4): for `0 < W ≤ ‖K‖ / 2` and `K̃ ∈ {K_j, K_j'}`,
  `‖[K̃ + z]_j - K̃‖ < W` if and only if `z ∈ B_W(0) + ℛ_j^*`.
-/

namespace WTruncation

/-- The coordinates `(x₁, x₂)` of `w = x₁ + x₂ ω`. -/
noncomputable def coord (w : ℂ) : ℝ × ℝ := (w.re + w.im / Real.sqrt 3, 2 * w.im / Real.sqrt 3)

/-- `⌊B⁻¹ x⌋`, the integer parts of the lattice coordinates of `x`. -/
noncomputable def cell (B x : ℂ) : ℤ × ℤ := (⌊(coord (x / B)).1⌋, ⌊(coord (x / B)).2⌋)

/-- `[x]_j = x - B_j ⌊B_j⁻¹ x⌋`. -/
noncomputable def red (B x : ℂ) : ℂ := x - B * eis (cell B x)

/-- The point `K_j = B_j (2/3, 1/3)ᵀ`. -/
noncomputable def Kpt (B : ℂ) : ℂ := B * (2 + ω) / 3

/-- The point `K_j' = B_j (1/3, 2/3)ᵀ`. -/
noncomputable def Kpt' (B : ℂ) : ℂ := B * (1 + 2 * ω) / 3

theorem sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

theorem sqrt3_ne_zero : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'

/-- `w = x₁ + x₂ ω` for `(x₁, x₂) = coord w`. -/
theorem coord_spec (w : ℂ) : w = ((coord w).1 : ℂ) + ((coord w).2 : ℂ) * ω := by
  apply Complex.ext
  · simp only [coord, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, ω_re,
      ω_im]
    ring
  · simp only [coord, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, ω_re,
      ω_im]
    field_simp
    ring

theorem coord_add (u v : ℂ) : coord (u + v) = ((coord u).1 + (coord v).1, (coord u).2 + (coord v).2) := by
  simp only [coord, Complex.add_re, Complex.add_im]
  ext <;> simp <;> ring

theorem coord_real_comb (x y : ℝ) : coord ((x : ℂ) + (y : ℂ) * ω) = (x, y) := by
  simp only [coord, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, ω_re, ω_im]
  have h := sqrt3_ne_zero
  ext
  · simp only
    field_simp
    ring
  · simp only
    field_simp
    ring

theorem coord_eis (n : ℤ × ℤ) : coord (eis n) = ((n.1 : ℝ), (n.2 : ℝ)) := by
  have h : eis n = (((n.1 : ℝ) : ℂ)) + (((n.2 : ℝ) : ℂ)) * ω := by
    simp [eis]
  rw [h, coord_real_comb]

/-- `B_j⁻¹ K_j = (2/3, 1/3)ᵀ`. -/
theorem coord_Kpt (B : ℂ) (hB : B ≠ 0) : coord (Kpt B / B) = (2 / 3, 1 / 3) := by
  have h : Kpt B / B = (((2 / 3 : ℝ) : ℂ)) + (((1 / 3 : ℝ) : ℂ)) * ω := by
    unfold Kpt
    field_simp
    push_cast
    ring
  rw [h, coord_real_comb]

/-- `B_j⁻¹ K_j' = (1/3, 2/3)ᵀ`. -/
theorem coord_Kpt' (B : ℂ) (hB : B ≠ 0) : coord (Kpt' B / B) = (1 / 3, 2 / 3) := by
  have h : Kpt' B / B = (((1 / 3 : ℝ) : ℂ)) + (((2 / 3 : ℝ) : ℂ)) * ω := by
    unfold Kpt'
    field_simp
    push_cast
    ring
  rw [h, coord_real_comb]

/-- The coordinates of a vector of length less than `1 / (2√3)` are less than `1/3` in absolute
value (the point `K̃` is at distance at least `‖K‖ / 2` from the boundary of the unit cell). -/
theorem abs_coord_lt (w : ℂ) (h : ‖w‖ ^ 2 < 1 / 12) :
    |(coord w).1| < 1 / 3 ∧ |(coord w).2| < 1 / 3 := by
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  have hu : (w.im / Real.sqrt 3) ^ 2 = w.im * w.im / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  constructor
  · apply abs_lt_of_sq_lt_sq _ (by norm_num)
    show (w.re + w.im / Real.sqrt 3) ^ 2 < (1 / 3) ^ 2
    nlinarith [sq_nonneg (w.re - 3 * (w.im / Real.sqrt 3)), mul_self_nonneg w.re]
  · apply abs_lt_of_sq_lt_sq _ (by norm_num)
    show (2 * w.im / Real.sqrt 3) ^ 2 < (1 / 3) ^ 2
    have e : (2 * w.im / Real.sqrt 3) ^ 2 = 4 * (w.im / Real.sqrt 3) ^ 2 := by ring
    rw [e, hu]
    nlinarith [mul_self_nonneg w.re]

/-- If `‖w‖ < ‖K‖ / 2`, the point `K̃ + w + G_j` lies in the cell `n` for `G_j = B n`. -/
theorem cell_eq (B Kt w : ℂ) (n : ℤ × ℤ) (hB : B ≠ 0) (hw : ‖w‖ < ‖B‖ / Real.sqrt 3 / 2)
    (hK : Kt = Kpt B ∨ Kt = Kpt' B) : cell B (Kt + w + B * eis n) = n := by
  have hpos : 0 < ‖B‖ := norm_pos_iff.mpr hB
  have h3 := sqrt3_pos
  have hdiv : (Kt + w + B * eis n) / B = Kt / B + w / B + eis n := by
    field_simp
  have hwB : ‖w / B‖ ^ 2 < 1 / 12 := by
    have h1 : ‖w / B‖ < 1 / Real.sqrt 3 / 2 := by
      rw [Complex.norm_div, div_lt_iff₀ hpos]
      calc ‖w‖ < ‖B‖ / Real.sqrt 3 / 2 := hw
        _ = 1 / Real.sqrt 3 / 2 * ‖B‖ := by ring
    have h2 := pow_lt_pow_left₀ h1 (norm_nonneg _) (two_ne_zero)
    have h4 : (1 / Real.sqrt 3 / 2) ^ 2 = 1 / 12 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rwa [h4] at h2
  obtain ⟨hc1, hc2⟩ := abs_coord_lt _ hwB
  rw [abs_lt] at hc1 hc2
  have hcoord : coord ((Kt + w + B * eis n) / B)
      = ((coord (Kt / B)).1 + (coord (w / B)).1 + (n.1 : ℝ),
        (coord (Kt / B)).2 + (coord (w / B)).2 + (n.2 : ℝ)) := by
    rw [hdiv, coord_add, coord_add, coord_eis]
  unfold cell
  rw [hcoord]
  rcases hK with rfl | rfl
  · rw [coord_Kpt B hB]
    ext
    · exact Int.floor_eq_iff.mpr ⟨by simp only; linarith, by simp only; linarith⟩
    · exact Int.floor_eq_iff.mpr ⟨by simp only; linarith, by simp only; linarith⟩
  · rw [coord_Kpt' B hB]
    ext
    · exact Int.floor_eq_iff.mpr ⟨by simp only; linarith, by simp only; linarith⟩
    · exact Int.floor_eq_iff.mpr ⟨by simp only; linarith, by simp only; linarith⟩

/-- **Lemma S2.4.** Let `0 < W ≤ ‖K‖ / 2` and `K̃ ∈ {K_j, K_j'}`. Then
`‖[K̃ + z]_j - K̃‖ < W` if and only if `z ∈ B_W(0) + ℛ_j^*`. -/
theorem reduce_iff (B Kt z : ℂ) (W : ℝ) (hB : B ≠ 0) (hW : W ≤ ‖B‖ / Real.sqrt 3 / 2)
    (hK : Kt = Kpt B ∨ Kt = Kpt' B) :
    ‖red B (Kt + z) - Kt‖ < W ↔ ∃ n : ℤ × ℤ, ‖z - B * eis n‖ < W := by
  constructor
  · intro h
    refine ⟨cell B (Kt + z), ?_⟩
    have e : red B (Kt + z) - Kt = z - B * eis (cell B (Kt + z)) := by
      unfold red
      ring
    rwa [e] at h
  · rintro ⟨n, hn⟩
    have hc := cell_eq B Kt (z - B * eis n) n hB (lt_of_lt_of_le hn hW) hK
    have e1 : Kt + (z - B * eis n) + B * eis n = Kt + z := by ring
    rw [e1] at hc
    have e : red B (Kt + z) - Kt = z - B * eis n := by
      unfold red
      rw [hc]
      ring
    rwa [e]

end WTruncation
