# Graph Report - TTG_DoS  (2026-12-11)

## Corpus Check
- 59 files · ~77,687 words
- Verdict: corpus is large enough that graph structure adds value.
- Unclassified: 93 file(s) not represented in the graph (top: .lean 84, (none) 5, .toml 4)
- WARNING: 93 of 158 files seen (59%) have no supported extractor and are missing from this graph entirely. It may look complete while representing only part of the codebase.

## Summary
- 422 nodes · 491 edges · 55 communities (38 shown, 17 thin omitted)
- Extraction: 100% EXTRACTED · 0% INFERRED · 0% AMBIGUOUS
- Token cost: 0 input · 0 output

## Graph Freshness
- Built from commit: `6c922c50`
- Run `git rev-parse HEAD` and compare to check if the graph is stale.
- Run `graphify update .` after code changes (no API cost).

## Community Hubs (Navigation)
- runtests.jl
- kpm.jl
- choose_W.jl
- interlayer.jl
- window.jl
- UnrelaxedTTGCUDAExt
- parameters.jl
- src/posteriori.jl
- compare_interlayer.jl
- moire_dos_gpu.jl
- dos_wcheck.jl
- errors.jl
- p_convergence.jl
- geometry.jl
- hamiltonian.jl
- dos_production.jl
- dos.jl
- compare_kernels_linecut.jl
- kernel_argument.jl
- production_linecut_gpu.jl
- linecuts_fine.jl
- plot_errors.jl
- intralayer.jl
- sell.jl
- linecuts.jl
- plot_linecuts.jl
- test_sweep_L_directory.jl
- continuum.jl
- UnrelaxedTTG
- compare_quadratures.jl
- plot_dos.jl
- cross_check_relaxed.jl
- ldos_convergence.jl
- production_linecut.jl
- check_dos_gpu.jl
- plot_pconv.jl
- reference.jl
- chain2.jl
- quadrature.jl
- ldos_from_moments.jl
- ldos_linecut.jl
- moire_dos.jl
- examples/posteriori.jl
- chain3.jl
- ldos_from_runs.jl
- plot_dos_wcheck.jl
- dos_extend.jl
- UnrelaxedTTG.jl
- plot_linecut_differences.jl
- Lean 4 verification
- chain4.jl
- CLAUDE.md
- .claude/CLAUDE.md
- scripts/README.md

## God Nodes (most connected - your core abstractions)
1. `UnrelaxedTTG.jl` - 13 edges
2. `UnrelaxedTTGCUDAExt` - 12 edges
3. `kpm_density!()` - 8 edges
4. `Label` - 7 edges
5. `gpu_ldos()` - 6 edges
6. `run_choose_W()` - 6 edges
7. `UnrelaxedTTG` - 6 edges
8. `angular()` - 6 edges
9. `Window` - 6 edges
10. `reference_and_restrictions()` - 5 edges

## Surprising Connections (you probably didn't know these)
- None detected - all connections are within the same source files.

## Import Cycles
- None detected.

## Communities (55 total, 17 thin omitted)

### Community 0 - "runtests.jl"
Cohesion: 0.09
Nodes (12): Random, Test, error(), jackson_error(), CUDA, LinearAlgebra, Printf, SparseArrays (+4 more)

### Community 1 - "kpm.jl"
Cohesion: 0.14
Nodes (15): default_kernel(), DeltaChebyshev, Gaussian, gaussian_nodes(), gaussian_tail_bound(), gaussian_window(), Jackson, Kernel (+7 more)

### Community 2 - "choose_W.jl"
Cohesion: 0.23
Nodes (14): choose_W(), gpu_format(), gpu_ldos(), CUDA, LinearAlgebra, Printf, SparseArrays, UnrelaxedTTG (+6 more)

### Community 3 - "interlayer.jl"
Cohesion: 0.23
Nodes (14): AnalyticRefit, angular(), chebyshev₃(), chebyshev₆(), closed_form_hankel(), fourier_hopping(), hankel(), HankelTable (+6 more)

### Community 4 - "window.jl"
Cohesion: 0.23
Nodes (12): dimension(), enumerate_window!(), Base.isless(), Label, label_size(), Base.length(), momentum(), search_window() (+4 more)

### Community 5 - "UnrelaxedTTGCUDAExt"
Cohesion: 0.21
Nodes (11): CUDA.CUSPARSE, chebyshev_moments(), CUDA, LinearAlgebra, SparseArrays, StaticArrays, UnrelaxedTTG, moments() (+3 more)

### Community 6 - "parameters.jl"
Cohesion: 0.29
Nodes (8): claim_directory(), lock_directory(), lock_folder(), process_running(), replace_file(), sync_file(), unlock_directory(), write_moments()

### Community 7 - "src/posteriori.jl"
Cohesion: 0.33
Nodes (9): Boundary, bracket_bound(), contour(), escape_norm(), flux_bound(), posteriori_bound(), spectral_distance(), tail() (+1 more)

### Community 8 - "compare_interlayer.jl"
Cohesion: 0.27
Nodes (9): compare_linecuts(), compare_models(), LinearAlgebra, Printf, SparseArrays, UnrelaxedTTG, operator_norm(), read_meta() (+1 more)

### Community 9 - "moire_dos_gpu.jl"
Cohesion: 0.22
Nodes (8): dos_point(), CUDA, LinearAlgebra, Printf, SparseArrays, StaticArrays, UnrelaxedTTG, moire_dos_gpu()

### Community 10 - "dos_wcheck.jl"
Cohesion: 0.22
Nodes (7): D(), CUDA, LinearAlgebra, Printf, SparseArrays, UnrelaxedTTG, subgrid_moments()

### Community 11 - "errors.jl"
Cohesion: 0.20
Nodes (6): CUDA, LinearAlgebra, Printf, SparseArrays, Statistics, UnrelaxedTTG

### Community 12 - "p_convergence.jl"
Cohesion: 0.24
Nodes (7): bound281(), LinearAlgebra, Printf, Statistics, UnrelaxedTTG, pconv(), rel()

### Community 13 - "geometry.jl"
Cohesion: 0.27
Nodes (5): connectedness_range(), dirac_separation(), others(), rotation(), Stack

### Community 14 - "hamiltonian.jl"
Cohesion: 0.36
Nodes (8): candidates(), coupling(), hamiltonian(), interlayer_entry(), interlayer_row_sum(), Model, neighbours(), spectral_bound()

### Community 15 - "dos_production.jl"
Cohesion: 0.22
Nodes (5): CUDA, LinearAlgebra, Printf, SparseArrays, UnrelaxedTTG

### Community 16 - "dos.jl"
Cohesion: 0.39
Nodes (8): batched_moments(), brillouin_dos(), kpm_scale(), Linecut, linecut(), moire_cell(), moire_dos(), momentum_ldos()

### Community 17 - "compare_kernels_linecut.jl"
Cohesion: 0.25
Nodes (3): Printf, Statistics, UnrelaxedTTG

### Community 18 - "kernel_argument.jl"
Cohesion: 0.25
Nodes (4): interlayer_meta(), Printf, UnrelaxedTTG, kernel_text()

### Community 19 - "production_linecut_gpu.jl"
Cohesion: 0.29
Nodes (7): CUDA, LinearAlgebra, Printf, SparseArrays, UnrelaxedTTG, linecut_gpu(), run_linecut()

### Community 20 - "linecuts_fine.jl"
Cohesion: 0.25
Nodes (5): CUDA, LinearAlgebra, Printf, SparseArrays, UnrelaxedTTG

### Community 21 - "plot_errors.jl"
Cohesion: 0.25
Nodes (3): CairoMakie, DelimitedFiles, Printf

### Community 22 - "intralayer.jl"
Cohesion: 0.32
Nodes (4): band_gap(), bloch(), neighbour_shells(), Shells

### Community 23 - "sell.jl"
Cohesion: 0.39
Nodes (6): chebyshev_moments(), reachable(), Base.size(), SlicedELL, SparseArrays.SparseMatrixCSC(), stored_orbitals()

### Community 24 - "linecuts.jl"
Cohesion: 0.29
Nodes (5): CUDA, LinearAlgebra, Printf, SparseArrays, UnrelaxedTTG

### Community 26 - "test_sweep_L_directory.jl"
Cohesion: 0.29
Nodes (5): CUDA, LinearAlgebra, Printf, SparseArrays, UnrelaxedTTG

### Community 27 - "continuum.jl"
Cohesion: 0.38
Nodes (4): ContinuumModel, hamiltonian(), moire_offset(), tunnelling()

### Community 28 - "UnrelaxedTTG"
Cohesion: 0.29
Nodes (6): LinearAlgebra, Printf, SparseArrays, SpecialFunctions, StaticArrays, UnrelaxedTTG

### Community 29 - "compare_quadratures.jl"
Cohesion: 0.33
Nodes (3): LinearAlgebra, Printf, UnrelaxedTTG

### Community 30 - "plot_dos.jl"
Cohesion: 0.33
Nodes (3): CairoMakie, DelimitedFiles, Printf

### Community 31 - "cross_check_relaxed.jl"
Cohesion: 0.40
Nodes (4): LinearAlgebra, StaticArrays, UnrelaxedTTG, RelaxedTTG

### Community 32 - "ldos_convergence.jl"
Cohesion: 0.40
Nodes (3): LinearAlgebra, Printf, UnrelaxedTTG

### Community 33 - "production_linecut.jl"
Cohesion: 0.40
Nodes (3): LinearAlgebra, Printf, UnrelaxedTTG

### Community 34 - "check_dos_gpu.jl"
Cohesion: 0.40
Nodes (4): CUDA, LinearAlgebra, Printf, UnrelaxedTTG

### Community 35 - "plot_pconv.jl"
Cohesion: 0.40
Nodes (3): CairoMakie, DelimitedFiles, Printf

### Community 36 - "reference.jl"
Cohesion: 0.60
Nodes (3): reference_bloch(), reference_fourier_hopping(), reference_hamiltonian()

### Community 48 - "UnrelaxedTTG.jl"
Cohesion: 0.12
Nodes (16): Choice of the interlayer model: Fang–Kaxiras or the analytic refit, Choice of the kernel: Gaussian, Jackson or delta-Chebyshev, Choosing W and L, Conventions, Files, Installation, Known limitations, Line cut on a GPU (+8 more)

### Community 50 - "Lean 4 verification"
Cohesion: 0.40
Nodes (4): `DosProofs/`: the results of Sections 2 and S2 to S4, Lean 4 verification, `ReviewChecks/`: elementary steps, `WTruncation/`: the W-truncation lemma and the connectedness of the window

## Knowledge Gaps
- **126 isolated node(s):** `UnrelaxedTTG`, `CUDA`, `Printf`, `LinearAlgebra`, `SparseArrays` (+121 more)
  These have ≤1 connection - possible missing edges or undocumented components. (Counts symbols only; 236 node(s) total have ≤1 connection when file, concept and rationale nodes are included.)
- **17 thin communities (<3 nodes) omitted from report** — run `graphify query` to explore isolated nodes.

## Suggested Questions
_Questions this graph is uniquely positioned to answer:_

- **What connects `UnrelaxedTTG`, `CUDA`, `Printf` to the rest of the system?**
  _126 weakly-connected nodes found - possible documentation gaps or missing edges._
- **Should `runtests.jl` be split into smaller, more focused modules?**
  _Cohesion score 0.09057971014492754 - nodes in this community are weakly interconnected._
- **Should `kpm.jl` be split into smaller, more focused modules?**
  _Cohesion score 0.1422924901185771 - nodes in this community are weakly interconnected._
- **Should `UnrelaxedTTG.jl` be split into smaller, more focused modules?**
  _Cohesion score 0.11764705882352941 - nodes in this community are weakly interconnected._