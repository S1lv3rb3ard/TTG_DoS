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
