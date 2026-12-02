import WTruncation.Hexagonal
import WTruncation.Concrete

/-!
# Equation (chi): the two cases for a base momentum in the Brillouin zone

Honeycomb lattice with reciprocal basis `b₁, b₂` (equal length, angle 120 degrees),
`K = (2 b₁ + b₂)/3`, `K' = (b₁ + 2 b₂)/3`, `ω = ½ ‖K - K'‖`. The Brillouin zone of the unrotated
layer is `Γ^* = {s b₁ + t b₂ : 0 ≤ s, t < 1}`.

* `omega_le_dist_of_mem_zone`: every `K`-point other than `K`, `K'` is at distance at least `ω`
  from every point of `Γ^*`.
* `le_infDist_of_mem_zone`: for `p ∈ Γ^*` and `W ≤ ω`, if `p` is at distance at least `W` from
  `K` and from `K'`, then `dist(p, 𝒦) ≥ W`. This is equation (chi) of the addendum:
  `χ = 1` if and only if `dist(q, 𝒦_j) < W`.
* `zero_label_dichotomy`: for the zero label of layer `j`, a base momentum `q ∈ Γ_j^*` and the
  point `K̃_j` of `{K_j, K_j'}` closest to `q`: the zero label lies in the window
  (`‖ζ‖ = ‖q - K̃_j‖ < W`, `χ = 1`), or its Dirac distance is at least `W` (`χ = 0`).
-/

namespace WTruncation

open Complex Metric

/-- `u² - uv + v² ≥ 1/12` if `|u| ≥ 1/3` or `|v| ≥ 1/3`. -/
theorem quad_ge_of_abs_ge (u v : ℝ) (h : 1 / 3 ≤ |u| ∨ 1 / 3 ≤ |v|) :
    1 / 12 ≤ u ^ 2 - u * v + v ^ 2 := by
  rcases h with h | h
  · have h2 : (1 / 3 : ℝ) ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs u]
      exact pow_le_pow_left₀ (by norm_num) h 2
    nlinarith [sq_nonneg (v - u / 2)]
  · have h2 : (1 / 3 : ℝ) ^ 2 ≤ v ^ 2 := by
      rw [← sq_abs v]
      exact pow_le_pow_left₀ (by norm_num) h 2
    nlinarith [sq_nonneg (u - v / 2)]

/-- For `0 ≤ s < 1`, an integer `m ≠ 0` and `1/3 ≤ a ≤ 2/3`: `|s - m - a| ≥ 1/3`. -/
theorem third_le_abs {s a : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (ha : 1 / 3 ≤ a) (ha' : a ≤ 2 / 3)
    {m : ℤ} (hm : m ≠ 0) : 1 / 3 ≤ |s - m - a| := by
  rcases lt_or_gt_of_ne hm with h | h
  · have h1 : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    exact le_trans (by linarith) (le_abs_self _)
  · have h1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    exact le_trans (by linarith) (neg_le_abs _)

section metric

variable (b₁ b₂ : ℂ) (hb : ‖b₁‖ = ‖b₂‖) (h12 : (b₁ * (starRingEnd ℂ) b₂).re = -‖b₁‖ ^ 2 / 2)

include hb h12

/-- Every `K`-point other than `K` and `K'` is at distance at least `ω = ½ ‖K - K'‖` from every
point of the Brillouin zone `Γ^* = {s b₁ + t b₂ : 0 ≤ s, t < 1}`. -/
theorem omega_le_dist_of_mem_zone {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (ht0 : 0 ≤ t)
    (ht1 : t < 1) {c : ℂ} (hc : c ∈ hexK b₁ b₂) (hK : c ≠ (2 * b₁ + b₂) / 3)
    (hK' : c ≠ (b₁ + 2 * b₂) / 3) :
    ‖(2 * b₁ + b₂) / 3 - (b₁ + 2 * b₂) / 3‖ / 2 ≤ dist ((s : ℂ) * b₁ + (t : ℂ) * b₂) c := by
  have hω : (‖(2 * b₁ + b₂) / 3 - (b₁ + 2 * b₂) / 3‖ / 2) ^ 2 = ‖b₁‖ ^ 2 * (1 / 12) := by
    rw [div_pow, sq_norm_K_sub_K' b₁ b₂ hb h12]
    ring
  have key : ∀ u v : ℝ, (1 / 3 ≤ |u| ∨ 1 / 3 ≤ |v|) →
      ‖(2 * b₁ + b₂) / 3 - (b₁ + 2 * b₂) / 3‖ / 2 ≤ ‖(u : ℂ) * b₁ + (v : ℂ) * b₂‖ := by
    intro u v huv
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hω, sq_norm_comb b₁ b₂ hb h12]
    exact mul_le_mul_of_nonneg_left (quad_ge_of_abs_ge u v huv) (by positivity)
  rcases hc with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩ <;> obtain ⟨m, n, rfl⟩ := mem_hexLattice.mp hg
  · have hmn : m ≠ 0 ∨ n ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hK
      rw [hcon.1, hcon.2]
      simp
    have e : (s : ℂ) * b₁ + (t : ℂ) * b₂ - ((2 * b₁ + b₂) / 3 + (m * b₁ + n * b₂))
        = ((s - m - 2 / 3 : ℝ) : ℂ) * b₁ + ((t - n - 1 / 3 : ℝ) : ℂ) * b₂ := by
      push_cast
      ring
    rw [dist_eq_norm, e]
    apply key
    rcases hmn with hm | hn
    · exact Or.inl (third_le_abs hs0 hs1 (by norm_num) le_rfl hm)
    · exact Or.inr (third_le_abs ht0 ht1 le_rfl (by norm_num) hn)
  · have hmn : m ≠ 0 ∨ n ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hK'
      rw [hcon.1, hcon.2]
      simp
    have e : (s : ℂ) * b₁ + (t : ℂ) * b₂ - ((b₁ + 2 * b₂) / 3 + (m * b₁ + n * b₂))
        = ((s - m - 1 / 3 : ℝ) : ℂ) * b₁ + ((t - n - 2 / 3 : ℝ) : ℂ) * b₂ := by
      push_cast
      ring
    rw [dist_eq_norm, e]
    apply key
    rcases hmn with hm | hn
    · exact Or.inl (third_le_abs hs0 hs1 le_rfl (by norm_num) hm)
    · exact Or.inr (third_le_abs ht0 ht1 (by norm_num) le_rfl hn)

/-- **Equation (chi).** For `p ∈ Γ^*` and `W ≤ ω`: if `p` is at distance at least `W` from `K`
and from `K'`, it is at distance at least `W` from the set of all `K`-points. -/
theorem le_infDist_of_mem_zone {s t W : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (ht0 : 0 ≤ t)
    (ht1 : t < 1) (hW : W ≤ ‖(2 * b₁ + b₂) / 3 - (b₁ + 2 * b₂) / 3‖ / 2)
    (hK : W ≤ ‖(s : ℂ) * b₁ + (t : ℂ) * b₂ - (2 * b₁ + b₂) / 3‖)
    (hK' : W ≤ ‖(s : ℂ) * b₁ + (t : ℂ) * b₂ - (b₁ + 2 * b₂) / 3‖) :
    W ≤ infDist ((s : ℂ) * b₁ + (t : ℂ) * b₂) (hexK b₁ b₂) := by
  rw [le_infDist ⟨_, K_mem_hexK b₁ b₂⟩]
  intro c hc
  by_cases h1 : c = (2 * b₁ + b₂) / 3
  · rw [h1, dist_eq_norm]
    exact hK
  · by_cases h2 : c = (b₁ + 2 * b₂) / 3
    · rw [h2, dist_eq_norm]
      exact hK'
    · exact hW.trans (omega_le_dist_of_mem_zone b₁ b₂ hb h12 hs0 hs1 ht0 ht1 hc h1 h2)

/-- **The two cases of eq. (entry).** Let `x₀` be the zero label of layer `j = lay x₀`
(`G x₀ = 0`), let `q = Rot(θ_j) (s b₁ + t b₂)` be a point of the Brillouin zone `Γ_j^*`, and let
`K̃_j = Rot(θ_j) Kt` be at least as close to `q` as `K_j` and `K_j'`. If `W ≤ ω`, then the zero
label lies in the window, `‖ζ_{x₀}‖ = ‖q - K̃_j‖ < W` (`χ = 1`), or its Dirac distance is at
least `W` (`χ = 0`). -/
theorem zero_label_dichotomy {ι Ω : Type*} [Fintype ι] (θ : ι → ℝ) (lay : Ω → ι)
    (G : Ω → ι → ℂ) (x₀ : Ω) (hG0 : ∀ t, G x₀ t = 0) (q Kt : ℂ) {s t W : ℝ}
    (hq : q = rot (θ (lay x₀)) ((s : ℂ) * b₁ + (t : ℂ) * b₂))
    (hs0 : 0 ≤ s) (hs1 : s < 1) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hW : W ≤ ‖(2 * b₁ + b₂) / 3 - (b₁ + 2 * b₂) / 3‖ / 2)
    (hmin : ‖q - rot (θ (lay x₀)) Kt‖ ≤ ‖q - rot (θ (lay x₀)) ((2 * b₁ + b₂) / 3)‖ ∧
      ‖q - rot (θ (lay x₀)) Kt‖ ≤ ‖q - rot (θ (lay x₀)) ((b₁ + 2 * b₂) / 3)‖) :
    ‖zeta θ q Kt lay G x₀‖ < W ∨ W ≤ dirac θ q lay G (hexK b₁ b₂) x₀ := by
  have hz : zeta θ q Kt lay G x₀ = q - rot (θ (lay x₀)) Kt := by
    simp [zeta, hG0, rot_zero]
  have hd : dirac θ q lay G (hexK b₁ b₂) x₀
      = infDist ((s : ℂ) * b₁ + (t : ℂ) * b₂) (hexK b₁ b₂) := by
    unfold dirac mom layerSet
    rw [infDist_rot_image]
    simp [hG0, hq, rot_neg_rot]
  rw [hz, hd]
  by_cases h : ‖q - rot (θ (lay x₀)) Kt‖ < W
  · exact Or.inl h
  · have e1 : ‖q - rot (θ (lay x₀)) ((2 * b₁ + b₂) / 3)‖
        = ‖(s : ℂ) * b₁ + (t : ℂ) * b₂ - (2 * b₁ + b₂) / 3‖ := by
      rw [hq, ← rot_sub, norm_rot]
    have e2 : ‖q - rot (θ (lay x₀)) ((b₁ + 2 * b₂) / 3)‖
        = ‖(s : ℂ) * b₁ + (t : ℂ) * b₂ - (b₁ + 2 * b₂) / 3‖ := by
      rw [hq, ← rot_sub, norm_rot]
    have h0 := not_lt.mp h
    exact Or.inr (le_infDist_of_mem_zone b₁ b₂ hb h12 hs0 hs1 ht0 ht1 hW
      (by linarith [hmin.1]) (by linarith [hmin.2]))

end metric

end WTruncation
