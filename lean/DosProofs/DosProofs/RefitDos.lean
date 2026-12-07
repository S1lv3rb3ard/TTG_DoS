import DosProofs.RealTrace
import DosProofs.GaussPert

/-!
# The change of the density of states under the refit (Section S4)

For two bounded self-adjoint operators `H₁, H₂` (for instance the Hamiltonians with the hopping
functions of Fang and Kaxiras and with the refit), the averages over `Ω_r` of the diagonal
entries of `δ_ε(E - H₁)` and `δ_ε(E - H₂)` differ by at most `‖H₁ - H₂‖/(π ε²)` for every `r`,
and so do their limits (the densities of states) whenever they exist.
-/

namespace DosProofs

open Complex Filter Topology

namespace TBData

variable {ι A : Type*} [DecidableEq ι] [Fintype ι] [Fintype A] [DecidableEq A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The averages over `Ω_r` of the diagonal entries of `δ_ε(E - H₁)` and `δ_ε(E - H₂)` differ by
at most `‖H₁ - H₂‖/(π ε²)`. -/
theorem realAvg_gauss_sub_le (D : TBData ι A) (b : HilbertBasis (Site ι A) ℂ H)
    {H₁ H₂ : H →L[ℂ] H} (h₁ : IsSelfAdjoint H₁) (h₂ : IsSelfAdjoint H₂) {ε : ℝ} (hε : 0 < ε)
    (E r : ℝ) :
    ‖D.realAvg b (cfc (fun x : ℝ ↦ gauss ε (E - x)) H₁) r
        - D.realAvg b (cfc (fun x : ℝ ↦ gauss ε (E - x)) H₂) r‖
      ≤ ‖H₁ - H₂‖ / (Real.pi * ε ^ 2) := by
  rw [← realAvg_sub]
  exact (D.norm_realAvg_le b _ r).trans (gauss_perturbation h₁ h₂ hε E)

/-- **The last inequality of Section S4**: if the densities of states
`𝒟_ε(E) = lim_r (average over Ω_r of the diagonal of δ_ε(E - H))` of `H₁` and `H₂` exist,
they differ by at most `‖H₁ - H₂‖/(π ε²)`. -/
theorem dos_sub_le (D : TBData ι A) (b : HilbertBasis (Site ι A) ℂ H)
    {H₁ H₂ : H →L[ℂ] H} (h₁ : IsSelfAdjoint H₁) (h₂ : IsSelfAdjoint H₂) {ε : ℝ} (hε : 0 < ε)
    (E : ℝ) {L₁ L₂ : ℂ}
    (hL₁ : Tendsto (fun r ↦ D.realAvg b (cfc (fun x : ℝ ↦ gauss ε (E - x)) H₁) r) atTop (𝓝 L₁))
    (hL₂ : Tendsto (fun r ↦ D.realAvg b (cfc (fun x : ℝ ↦ gauss ε (E - x)) H₂) r) atTop (𝓝 L₂)) :
    ‖L₁ - L₂‖ ≤ ‖H₁ - H₂‖ / (Real.pi * ε ^ 2) :=
  le_of_tendsto (hL₁.sub hL₂).norm
    (Eventually.of_forall fun r ↦ D.realAvg_gauss_sub_le b h₁ h₂ hε E r)

end TBData

end DosProofs
