# Lean 4 verification

Lean 4.35.0 with Mathlib v4.35.0 (`lean-toolchain`, `lakefile.toml` and `lake-manifest.json` in
each project). No file contains `sorry`. In each project, `lake exe cache get` followed by
`lake build` builds everything; Mathlib is fetched by Lake and is not part of this repository.

## `WTruncation/`: the W-truncation lemma and the connectedness of the window

28 files, 352 theorems. `build_log_PC_2026-11-20.txt` is the log of the build of 20 November 2026
(3163 jobs, completed successfully), and `axioms_2026-11-20.txt` is the output of `Axioms.lean`
(`#print axioms` for every theorem): only `propext`, `Classical.choice` and `Quot.sound` occur.

Final statements, with the names of the manuscript (draft of 1 December 2026):

| Manuscript | Lean | File |
|---|---|---|
| Theorem S1.4 (connectedness of the window of one layer) | `layerconnect` | `Layerconnect.lean` |
| Corollary S1.1 (all layers, common W and μ) | `cor_connect` | `Corollary.lean` |
| Lemmas S2.3 to S2.5 (moiré lattice, lattice points in a disc, reduction to the unit cell) | | `Disk.lean`, `Reduce.lean` |
| Lemma 2.4 (W-truncation error) | `w_truncation_lemma_sharp`, `w_truncation_lemma_hex_sharp` | `Sharp.lean` |

The files follow the steps of the proof of Lemma 2.4 in the supplementary material: one
interlayer entry and the cone (`Hop`, `Cone`, `Hexagonal`), the rings (`Rings`, `Count`), the gap
of the compressions (`Compression`, `Gap`, `Block`), the contour integral of the Gaussian
(`Contour`, `Resolvent`, `Gaussian`, `ContourBound`), the decay along the chain of rings
(`Blocks`, `RingChain`), and the statement (`Labels`, `Entry`, `Concrete`, `Zone`, `Lemma`,
`Sharp`). `Lemma.lean` has the ring step `s (τ + W)`; `Sharp.lean` has the step `s τ` with
`s = 2 max |sin((θ_j − θ_k)/2)|`, which is the denominator of `N_W` in the manuscript. In the
comments, "the addendum" is the working note in which the lemma was restated before it entered
the manuscript.

What the Lean statements do and do not cover:

- The trilayer Hamiltonian is not constructed in Lean. The lemma is proved for every pair of
  operators `D + V` with the structure `IsLayerOperator` (in `Concrete.lean`): `D` and `V` are
  self-adjoint, the entries of `D` connect only labels of the same layer with the same
  reciprocal lattice vectors (first line of (2.53)), the entries of `V` connect only labels of
  two different layers that satisfy the support condition (2.54) with momentum of length at
  most `τ`, and `‖V‖ ≤ h`.
- The hypothesis (2.66) enters as a condition on the spectra of the site blocks of `D` for one
  energy `E`.
- The density of states enters as a weighted sum of diagonal entries with nonnegative weights of
  sum at most 1.
- The bound uses `W ≤ ½‖K − K′‖`. The other conditions on `W` of the lemma are those of
  Corollary S1.1, under which the window is the connected set; the two results are separate
  Lean statements and are not joined into one.
- The constant of the bound is 5, and `N_W = 0` is allowed.

## `ReviewChecks/`: elementary steps

- `ReviewChecks.lean`: 9 arithmetic statements used when the manuscript was checked against the
  code (the shells of Appendix A over nonnegative pairs miss the value 4, the Brillouin-zone grid
  with N = 4, and similar).
- `DraftChecks.lean`: 23 arithmetic and triangle-inequality steps of the corrections of
  1 December 2026 (the moiré cell lies in the disc, invariance of the shifted momenta, the
  valley condition (S1.14), the translated label sets, constants and weights).

`build_log_2026-12-02.txt` is the log of the build of both files (2179 jobs, completed
successfully, standard axioms only).

Not formalized: Proposition 2.3 (the moiré-cell rule), Lemmas S2.1, S2.2 and S2.9, the proof of
Theorem 2.14, the bounds for the N-, τ- and L-truncations and for the Chebyshev approximation.
These are proved in the text only.

## `DosProofs/`: the results of Sections 2 and S2 to S4

50 files, 974 theorems. The library imports `WTruncation` from the neighboring folder (see
`lakefile.toml`), so both folders are needed; run `lake exe cache get` and `lake build` in
`DosProofs/`. `build_log_2026-12-06.txt` is the log of the build of 6 December 2026 (3326 jobs,
completed successfully). `AxiomsDos.lean` prints the axioms of every theorem of the library;
its output `axioms_2026-12-06.txt` ends with `DosProofs: 974 theorems checked` and an empty list
of theorems with axioms other than `propext`, `Classical.choice` and `Quot.sound`.

Declaration index, with the numbers of the draft of 6 December 2026. The doc comments in the
Lean files use the numbers of the draft of 4 December, in which the supplementary Lemmas S2.3 to
S2.9 below were numbered S2.3 to S2.8 without the two new Lemmas S2.3 and S2.9 (for example,
the resolvent bound, now Lemma S2.10, is called Lemma S2.8 there).

| Result | Lean | File |
|---|---|---|
| Proposition 2.1 (momentum Hamiltonian) | `momentum_formula`, `momentum_unique`, `bloch_Hmat` | `BlochL2.lean`, `RealSpace.lean` |
| Proposition 2.2 (reciprocal Hamiltonian) | `intertwine` | `Momentum.lean` |
| Lemma 2.1 (ergodic inner product) | `tendsto_ergAvg`, `ergInner_unfold`, `ergInner_conj`, `ergInner_lin`, `ergInner_self_nonneg`, `unfold_eq_zero_of_ergInner` | `RecTrace.lean` |
| Theorem 2.14 (equality of the traces) | `trace_eq_calT_eq_trace`, `trace_rec_eq_calT` | `RecTrace.lean` |
| Corollary 2.1 (densities of states) | `dos_eq_calT` | `RecTrace.lean` |
| Lemma 2.2 (N-discretization), general f and δ_ε | `errorN_contour_manuscript`, `errorN_calT_contour`, `errorN_manuscript`, `errorN_calT_gauss` | `ErrorNContour.lean`, `CellIntegral.lean`, `ErrorN.lean` |
| Lemma 2.3 (τ-truncation) | `errorTau`, `errorTau_first` | `TightBinding.lean`, `GaussPert.lean` |
| Lemma 2.4 (W-truncation) on the grid of the functional | see `WTruncation/` and `Cumulative.lean` | |
| Lemma 2.5 (L-truncation) | `RModel.errorL_manuscript`, `RModel.errorL`, `RModel.errorL_entry` | `LError.lean` |
| Lemma 2.6 (Chebyshev approximation) | `errorP`, `chebCoeff_tail_le_gaussian` | `ChebyshevApprox.lean`, `ChebyshevTail.lean` |
| Proposition 2.3 (moiré-cell rule) | `RModel.moire_ii`, `zeta_shift`, `mem_window_shift`, `RModel.diag_cfc_window_cutoff_shift` | `Continuity.lean`, `Window.lean`, `ModelCovariance.lean` |
| Theorem 2.16 (accumulated error) | `TBData.cumulative` | `Cumulative.lean` |
| Lemma S2.1 (covariance) | `RModel.exists_unitary_conj_shift`, `RModel.diag_cfc_eq_zeroLab` | `ModelCovariance.lean`, `UnitaryCovariance.lean` |
| Lemma S2.2 (character averages) | `character_average_tendsto_one`, `character_average_tendsto_zero` | `Characters.lean` |
| Lemma S2.3 (trilayer ergodic average) | `tendsto_avg_periodic` | `RecTrace.lean` |
| Lemma S2.7 (periodicity of f_jα) | `RModel.diag_cfc_periodic` | `ModelCovariance.lean` |
| Lemma S2.8 and Corollary S2.2 (analytic extension) | `stripPeriodic_diag_contour`, `stripPeriodic_diag`, `stripFamily_Tc` | `ErrorNContour.lean`, `AnalyticModel.lean` |
| Lemma S2.9 (finite range of the truncated matrix) | `Hopping.spread_sub_le`, `RModel.HW_range` | `LError.lean` |
| Lemma S2.10 (decay of the resolvent) | `RModel.resolvent_decay_manuscript_dist`, `resolvent_entry_decay_dist` | `ResolventDist.lean` |
| Finite propagation and (S2.90) in the proof of Lemma 2.5 | `pow_proj_apply`, `gauss_diag_proj_sub_le`, `chebCoeff_tail_le_exp` | `FinitePropagation.lean`, `ChebyshevAll.lean` |
| Lemma S2.11 (lattice sums) | `lattice_tail_sum` | `LatticeTail.lean` |
| Proposition S2.1 (Chebyshev tail) | `chebCoeff_tail_le` | `ChebyshevTail.lean` |
| Theorem S4.1 (refit satisfies the assumptions) and the strip hypothesis (2.48) | `refitTable_realData`, `RefitParams.fam_fourier_decay`, `RefitParams.ext` | `Refit.lean`, `RefitExt.lean` |
| Section S4: the Fang–Kaxiras transform does not decay exponentially | `FKParams.not_fourier_decay` | `FKDecay.lean` |
| Lemma S4.1 and (A.17) (Hankel transforms of the refit) | `hankel_laguerre`, `hankel_refitV` | `Hankel.lean` |
| Section S4: change of the density of states under the refit | `dos_sub_le` | `RefitDos.lean` |

Remark 2.15 of the manuscript states the form in which each result is checked: in particular,
the trilayer operators are built from tight-binding data with hexagonal layers rotated by the
angles θ_j, Lemma 2.5 and Lemmas S2.9 and S2.10 are checked for one window radius
W_1 = W_2 = W_3 = W, and Lemma 2.4 is checked for operators with the structure described above.
