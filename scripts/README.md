# Scripts for the figures of the Results section

These scripts produced the figures and tables of Section 3 of the manuscript (draft of
1 December 2026) with UnrelaxedTTG.jl 0.8.0 on one NVIDIA RTX 3080 (10 GB). All use the refit
(6, 7) of the interlayer hopping, τ = 8.5, δ = 6.5 (version 0.8.0; from version 0.9.0 the scripts use
`CUTOFF`, τ = 8.5, δ = 1), the Gaussian kernel with P s ε = 4, and,
on the GPU, `ComplexF32` with entries of modulus at most 1e-5 eV removed.

Run them from the repository root. They expect

- `env/`: a Julia environment with this package (`Pkg.develop(path = ".")`) and CUDA.jl,
- `runs/`: created by the scripts, one folder per run (moments, `meta.txt`, logs), resumable,
- for the plot scripts, an environment with CairoMakie.

`env/`, `runs/` and `figures/` are in `.gitignore`. The run data are not part of the repository.

| Manuscript | Computation | Plot |
|---|---|---|
| Figures 4 to 7 (line cuts, continuum and tight-binding) and Table 1 (choice of W and L) | `linecuts.jl`, `linecuts_fine.jl`, then `ldos_from_runs.jl` | `plot_linecuts.jl` |
| Figure 8 (W- and L-errors) | `errors.jl` | `plot_errors.jl` |
| Figure 9 (N-error) and Figure 10 (density of states) | `dos_wcheck.jl` (choice of W), `dos_production.jl`, `dos_extend.jl` (from N* = 24 to 48) | `plot_dos.jl`, `plot_dos_wcheck.jl` |
| Figure 11 (P-convergence) | `p_convergence.jl` | `plot_pconv.jl` |
| Table S1 (the two discretizations of the density of states, CPU, double precision) | `compare_quadratures.jl`, output in `compare_quadratures_output.txt` | |

`chain.jl`, `chain2.jl` and `chain3.jl` are the job queues as they were run (one GPU job after
another, each waiting for a line in the log of the previous one); they record the order and the
arguments. `check_dos_gpu.jl` compares the GPU driver of the density of states with the CPU rule
`moire_dos`, and `test_sweep_L_directory.jl` checks the stored moments of `sweep_L`.

Two remarks:

- The header comments cite figure and equation numbers of an earlier draft ("Fig. 5.1 to 5.5",
  "(4.39)", "(5.2)", "Appendix G"). In the draft of 1 December these are Figures 4 to 10, the
  rule (2.85), the errors (3.4) to (3.6) and Appendix B.
- Compared with the copies that were run, only the location of the package changed (the
  package is the repository root here, so `examples/` is next to `scripts/`). The scripts were
  not run again from this layout.
