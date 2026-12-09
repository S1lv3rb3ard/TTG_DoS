# Graph Report - TTG_DoS  (2026-12-08)

## Corpus Check
- cluster-only mode — file stats not available

## Summary
- 380 nodes · 451 edges · 48 communities (36 shown, 12 thin omitted)
- Extraction: 100% EXTRACTED · 0% INFERRED · 0% AMBIGUOUS
- Token cost: 0 input · 0 output

## Graph Freshness
- Built from commit: `7df058d6`
- Run `git rev-parse HEAD` and compare to check if the graph is stale.
- Run `graphify update .` after code changes (no API cost).

## Community Hubs (Navigation)
- Community 0
- Community 1
- Community 2
- Community 3
- Community 4
- Community 5
- Community 6
- Community 7
- Community 8
- Community 9
- Community 10
- Community 11
- Community 12
- Community 13
- Community 14
- Community 15
- Community 16
- Community 17
- Community 18
- Community 19
- Community 20
- Community 21
- Community 22
- Community 23
- Community 24
- Community 25
- Community 26
- Community 27
- Community 28
- Community 29
- Community 30
- Community 31
- Community 32
- Community 33
- Community 34
- Community 35
- Community 36
- Community 37
- Community 38
- Community 39
- Community 40
- Community 41
- Community 42
- Community 43
- Community 44
- Community 45
- Community 46

## God Nodes (most connected - your core abstractions)
1. `UnrelaxedTTGCUDAExt` - 12 edges
2. `kpm_density!()` - 7 edges
3. `Label` - 7 edges
4. `gpu_ldos()` - 6 edges
5. `run_choose_W()` - 6 edges
6. `UnrelaxedTTG` - 6 edges
7. `angular()` - 6 edges
8. `Window` - 6 edges
9. `DeltaChebyshev` - 5 edges
10. `truncation_bound()` - 5 edges

## Surprising Connections (you probably didn't know these)
- None detected - all connections are within the same source files.

## Import Cycles
- None detected.

## Communities (48 total, 12 thin omitted)

### Community 0 - "Community 0"
Cohesion: 0.09
Nodes (12): Random, Test, error(), jackson_error(), CUDA, LinearAlgebra, Printf, SparseArrays (+4 more)

### Community 1 - "Community 1"
Cohesion: 0.15
Nodes (13): DeltaChebyshev, Gaussian, gaussian_nodes(), gaussian_tail_bound(), gaussian_window(), Jackson, Kernel, kpm_density!() (+5 more)

### Community 2 - "Community 2"
Cohesion: 0.23
Nodes (14): choose_W(), gpu_format(), gpu_ldos(), CUDA, LinearAlgebra, Printf, SparseArrays, UnrelaxedTTG (+6 more)

### Community 3 - "Community 3"
Cohesion: 0.23
Nodes (14): AnalyticRefit, angular(), chebyshev₃(), chebyshev₆(), closed_form_hankel(), fourier_hopping(), hankel(), HankelTable (+6 more)

### Community 4 - "Community 4"
Cohesion: 0.23
Nodes (12): dimension(), enumerate_window!(), Base.isless(), Label, label_size(), Base.length(), momentum(), search_window() (+4 more)

### Community 5 - "Community 5"
Cohesion: 0.21
Nodes (11): CUDA.CUSPARSE, chebyshev_moments(), CUDA, LinearAlgebra, SparseArrays, StaticArrays, UnrelaxedTTG, moments() (+3 more)

### Community 6 - "Community 6"
Cohesion: 0.29
Nodes (8): claim_directory(), lock_directory(), lock_folder(), process_running(), replace_file(), sync_file(), unlock_directory(), write_moments()

### Community 7 - "Community 7"
Cohesion: 0.33
Nodes (9): Boundary, bracket_bound(), contour(), escape_norm(), flux_bound(), posteriori_bound(), spectral_distance(), tail() (+1 more)

### Community 8 - "Community 8"
Cohesion: 0.27
Nodes (9): compare_linecuts(), compare_models(), LinearAlgebra, Printf, SparseArrays, UnrelaxedTTG, operator_norm(), read_meta() (+1 more)

### Community 9 - "Community 9"
Cohesion: 0.22
Nodes (8): dos_point(), CUDA, LinearAlgebra, Printf, SparseArrays, StaticArrays, UnrelaxedTTG, moire_dos_gpu()

### Community 10 - "Community 10"
Cohesion: 0.22
Nodes (7): D(), CUDA, LinearAlgebra, Printf, SparseArrays, UnrelaxedTTG, subgrid_moments()

### Community 11 - "Community 11"
Cohesion: 0.20
Nodes (6): CUDA, LinearAlgebra, Printf, SparseArrays, Statistics, UnrelaxedTTG

### Community 12 - "Community 12"
Cohesion: 0.24
Nodes (7): bound281(), LinearAlgebra, Printf, Statistics, UnrelaxedTTG, pconv(), rel()

### Community 13 - "Community 13"
Cohesion: 0.27
Nodes (5): connectedness_range(), dirac_separation(), others(), rotation(), Stack

### Community 14 - "Community 14"
Cohesion: 0.36
Nodes (8): candidates(), coupling(), hamiltonian(), interlayer_entry(), interlayer_row_sum(), Model, neighbours(), spectral_bound()

### Community 15 - "Community 15"
Cohesion: 0.22
Nodes (5): CUDA, LinearAlgebra, Printf, SparseArrays, UnrelaxedTTG

### Community 16 - "Community 16"
Cohesion: 0.39
Nodes (8): batched_moments(), brillouin_dos(), kpm_scale(), Linecut, linecut(), moire_cell(), moire_dos(), momentum_ldos()

### Community 17 - "Community 17"
Cohesion: 0.25
Nodes (3): Printf, Statistics, UnrelaxedTTG

### Community 18 - "Community 18"
Cohesion: 0.25
Nodes (3): interlayer_meta(), Printf, UnrelaxedTTG

### Community 19 - "Community 19"
Cohesion: 0.29
Nodes (7): CUDA, LinearAlgebra, Printf, SparseArrays, UnrelaxedTTG, linecut_gpu(), run_linecut()

### Community 20 - "Community 20"
Cohesion: 0.25
Nodes (5): CUDA, LinearAlgebra, Printf, SparseArrays, UnrelaxedTTG

### Community 21 - "Community 21"
Cohesion: 0.25
Nodes (3): CairoMakie, DelimitedFiles, Printf

### Community 22 - "Community 22"
Cohesion: 0.32
Nodes (4): band_gap(), bloch(), neighbour_shells(), Shells

### Community 23 - "Community 23"
Cohesion: 0.39
Nodes (6): chebyshev_moments(), reachable(), Base.size(), SlicedELL, SparseArrays.SparseMatrixCSC(), stored_orbitals()

### Community 24 - "Community 24"
Cohesion: 0.29
Nodes (5): CUDA, LinearAlgebra, Printf, SparseArrays, UnrelaxedTTG

### Community 26 - "Community 26"
Cohesion: 0.29
Nodes (5): CUDA, LinearAlgebra, Printf, SparseArrays, UnrelaxedTTG

### Community 27 - "Community 27"
Cohesion: 0.38
Nodes (4): ContinuumModel, hamiltonian(), moire_offset(), tunnelling()

### Community 28 - "Community 28"
Cohesion: 0.29
Nodes (6): LinearAlgebra, Printf, SparseArrays, SpecialFunctions, StaticArrays, UnrelaxedTTG

### Community 29 - "Community 29"
Cohesion: 0.33
Nodes (3): LinearAlgebra, Printf, UnrelaxedTTG

### Community 30 - "Community 30"
Cohesion: 0.33
Nodes (3): CairoMakie, DelimitedFiles, Printf

### Community 31 - "Community 31"
Cohesion: 0.40
Nodes (4): LinearAlgebra, StaticArrays, UnrelaxedTTG, RelaxedTTG

### Community 32 - "Community 32"
Cohesion: 0.40
Nodes (3): LinearAlgebra, Printf, UnrelaxedTTG

### Community 33 - "Community 33"
Cohesion: 0.40
Nodes (3): LinearAlgebra, Printf, UnrelaxedTTG

### Community 34 - "Community 34"
Cohesion: 0.40
Nodes (4): CUDA, LinearAlgebra, Printf, UnrelaxedTTG

### Community 35 - "Community 35"
Cohesion: 0.40
Nodes (3): CairoMakie, DelimitedFiles, Printf

### Community 36 - "Community 36"
Cohesion: 0.60
Nodes (3): reference_bloch(), reference_fourier_hopping(), reference_hamiltonian()

## Knowledge Gaps
- **124 isolated node(s):** `Random`, `Test`, `CUDA`, `LinearAlgebra`, `Printf` (+119 more)
  These have ≤1 connection - possible missing edges. (Counts symbols only; 205 node(s) total have ≤1 connection when file, concept and rationale nodes are included.)
- **12 thin communities (<3 nodes) omitted from report** — run `graphify query` to explore isolated nodes.

## Suggested Questions
_Questions this graph is uniquely positioned to answer:_

- **What connects `Random`, `Test`, `CUDA` to the rest of the system?**
  _124 weakly-connected nodes found - possible missing edges._
- **Should `Community 0` be split into smaller, more focused modules?**
  _Cohesion score 0.09486166007905138 - nodes in this community are weakly interconnected._
- **Should `Community 1` be split into smaller, more focused modules?**
  _Cohesion score 0.14761904761904762 - nodes in this community are weakly interconnected._