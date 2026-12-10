# Finished Configurations

Deadly Triad - DMFT is completing 1584 off-policy reinforcement learning configurations. This release includes the derivations, proofs, and GPU results for `V0001`–`V0040`. The audit manifest in each configuration records the isolated agent calls (`shared_history_messages == 0`, `allow_locked_fallback == false`).

## Per-Configuration Artifact Layout

Each example folder is organized into 6 deterministic stages:

```text
Vxxxx_<Route>_DMFT/
├── 00_audit/
│   ├── agent_isolation_manifest.json    # Cryptographic SHA-256 prompt/output hashes & zero-history proof for all 34/37 isolated agents
│   ├── workflow_run_manifest.json       # Full configuration spec, DMFT route, verification flags, and GPU aggregate error metrics
│   └── workflow_console.log             # Archival dual-lane execution transcript
├── 01_microscopic_equations/
│   ├── Vxxxx_microscopic_equations.json # Symbol- & structurally-validated microscopic RL equations (6 to 10 equations)
│   └── Vxxxx_microscopic_equations.tex  # LaTeX microscopic equation sheet
├── 02_math_and_wolfram/
│   ├── Step01_conclusion.tex            # ... through Step10 (Gaussian) or Step11 (NGQ)
│   ├── Step01_derivation.wls            # Wolfram symbolic verification script (Anti-Tautology + 3-point rational spot-checks)
│   └── Step01_verified.json             # Stepwise causal chain metadata & verified Wolfram assertion logs
├── 03_formal_verification/
│   ├── lean4/
│   │   ├── ActiveProof/Step01.lean      # ... through Step10/11.lean (0 sorry, 0 custom axioms)
│   │   ├── MasterChain_Vxxxx_DMFT.lean  # End-to-end multi-sector Lean 4.15 master theorem
│   │   └── verification_log.txt         # Full Lean 4 build & `#print axioms` kernel audit log
│   └── coq/
│       ├── Step01.v                     # ... through Step10/11.v (0 Admitted, 0 custom Axioms)
│       ├── MasterChain_Vxxxx_DMFT.v     # End-to-end Coq 8.20.1 master theorem
│       └── verification_log.txt         # Full `coqc` + standalone `coqchk -silent -o` kernel audit log
├── 04_compute_and_curves/
│   ├── micro_mc_impl.py                 # Synthesized 10,000-dimension x 10,000-trajectory Microscopic Monte Carlo module
│   ├── macro_dmft_impl.py               # Synthesized closed Macroscopic DMFT solver (isolated from micro_mc_impl.py)
│   ├── remote_grid_runner.py            # 7-suite, 104-condition GPU benchmark & 16 contrast-line evaluator
│   ├── deadly_triad_grid.json           # Frozen 104-condition experimental grid specification
│   └── results/
│       ├── Vxxxx_macro_vs_micro_verification.png  # 4-panel verification summary (S1 4x4, trajectories, stratified regimes, 1/sqrt(N) scaling)
│       ├── Vxxxx_contrast_lines_panels.png        # 16-panel single-variable contrast lines (Solid = 10k Micro MC, Dashed = Macro DMFT)
│       ├── Vxxxx_master_compute_summary.json      # Full quantitative summary across all 7 suites & 104 conditions
│       ├── Vxxxx_grid_all_conditions_metrics.csv  # Per-condition relative L2 & Frobenius error table
│       ├── Vxxxx_contrast_lines_index.json        # Structured index for CL01..CL16
│       └── Vxxxx_macro_micro_averaged_curves.json # Step-by-step macroscopic vs. 10k-microscopic curves across T=1000 transitions
└── 05_pdf_derivation/
    ├── Vxxxx_DMFT_Derivation_Conclusions.tex      # Locked formula-slot LaTeX source
    └── Vxxxx_DMFT_Derivation_Conclusions.pdf      # Compiled end-to-end mathematical derivation PDF
```

## Results for `V0001`–`V0040`

All 40 configurations (`31` `GAUSSIAN_10_STEP` and `9` `NGQ_11_STEP` emphatic-trace configurations) pass Wolfram symbolic verification, Lean 4.15 (`0 sorry`), Coq 8.20.1 (`0 Admitted` + `coqchk`), 104-condition GPU evaluation (baseline $N = 10{,}000$, $R = 10{,}000$), and local `pdflatex` compilation. Full tabular metrics are also available in [`../data/v0001_v0040_certified_benchmark.csv`](../data/v0001_v0040_certified_benchmark.csv).

| Config | Tuple `(Obj, Solv, Beh, Samp, kc, ka)` | Route | Steps | S1 4x4 Dyn L2 | S1 4x4 Noise Frob | Global-$C^2$ Dyn L2 | Global-$C^2$ Noise Frob |
| --- | --- | --- | :---: | :---: | :---: | :---: | :---: |
| `V0001` | `(J, TD, A, I, unit, unit)` | Gaussian | 10 | 0.31% | 3.00% | 0.18% | 3.86% |
| `V0002` | `(J, TD, A, I, unit, fixed)` | Gaussian | 10 | 0.29% | 2.89% | 0.18% | 3.82% |
| `V0003` | `(J, TD, A, I, unit, exact)` | Gaussian | 10 | 0.32% | 2.97% | 0.18% | 3.88% |
| `V0004` | `(J, TD, A, I, unit, learned)` | Gaussian | 10 | 0.33% | 3.26% | 0.19% | 4.04% |
| `V0005` | `(J, TD, A, I, fixed, unit)` | Gaussian | 10 | 0.35% | 2.95% | 0.18% | 3.79% |
| `V0006` | `(J, TD, A, I, fixed, fixed)` | Gaussian | 10 | 0.33% | 2.88% | 0.18% | 3.72% |
| `V0007` | `(J, TD, A, I, fixed, exact)` | Gaussian | 10 | 0.35% | 2.89% | 0.18% | 3.80% |
| `V0008` | `(J, TD, A, I, fixed, learned)` | Gaussian | 10 | 0.37% | 3.39% | 0.19% | 4.00% |
| `V0009` | `(J, TD, A, I, exact, unit)` | Gaussian | 10 | 4.18% | 5.19% | 0.20% | 4.47% |
| `V0010` | `(J, TD, A, I, exact, fixed)` | Gaussian | 10 | 0.28% | 2.75% | 0.21% | 3.88% |
| `V0011` | `(J, TD, A, I, exact, exact)` | Gaussian | 10 | 0.29% | 3.11% | 0.20% | 3.88% |
| `V0012` | `(J, TD, A, I, exact, learned)` | Gaussian | 10 | 4.19% | 5.38% | 0.22% | 4.50% |
| `V0013` | `(J, TD, A, I, learned, unit)` | Gaussian | 10 | 4.16% | 5.08% | 0.20% | 3.60% |
| `V0014` | `(J, TD, A, I, learned, fixed)` | Gaussian | 10 | 0.30% | 3.16% | 0.20% | 3.31% |
| `V0015` | `(J, TD, A, I, learned, exact)` | Gaussian | 10 | 0.33% | 3.39% | 0.20% | 3.37% |
| `V0016` | `(J, TD, A, I, learned, learned)` | Gaussian | 10 | 0.33% | 3.47% | 0.20% | 3.37% |
| `V0017` | `(J, TD, A, M, unit, unit)` | Gaussian | 10 | 0.96% | 2.24% | 0.51% | 3.16% |
| `V0018` | `(J, TD, A, M, unit, fixed)` | Gaussian | 10 | 0.96% | 2.28% | 0.51% | 3.53% |
| `V0019` | `(J, TD, A, M, unit, exact)` | Gaussian | 10 | 0.99% | 2.31% | 0.43% | 3.61% |
| `V0020` | `(J, TD, A, M, unit, trace)` | NGQ-DMFT | 11 | 1.12% | 2.92% | 1.12% | 2.92% |
| `V0021` | `(J, TD, A, M, unit, learned)` | Gaussian | 10 | 1.00% | 2.27% | 0.52% | 3.39% |
| `V0022` | `(J, TD, A, M, fixed, unit)` | Gaussian | 10 | 0.97% | 2.08% | 0.52% | 3.16% |
| `V0023` | `(J, TD, A, M, fixed, fixed)` | Gaussian | 10 | 0.98% | 2.11% | 0.55% | 3.35% |
| `V0024` | `(J, TD, A, M, fixed, exact)` | Gaussian | 10 | 0.99% | 2.12% | 0.48% | 3.49% |
| `V0025` | `(J, TD, A, M, fixed, trace)` | NGQ-DMFT | 11 | 1.12% | 3.04% | 1.21% | 2.71% |
| `V0026` | `(J, TD, A, M, fixed, learned)` | Gaussian | 10 | 1.00% | 2.10% | 0.56% | 3.47% |
| `V0027` | `(J, TD, A, M, exact, unit)` | Gaussian | 10 | 0.96% | 2.04% | 0.48% | 4.13% |
| `V0028` | `(J, TD, A, M, exact, fixed)` | Gaussian | 10 | 0.96% | 2.04% | 0.47% | 4.03% |
| `V0029` | `(J, TD, A, M, exact, exact)` | Gaussian | 10 | 0.97% | 2.06% | 0.45% | 4.60% |
| `V0030` | `(J, TD, A, M, exact, trace)` | NGQ-DMFT | 11 | 1.00% | 2.34% | 1.17% | 2.34% |
| `V0031` | `(J, TD, A, M, exact, learned)` | Gaussian | 10 | 0.98% | 2.11% | 0.49% | 4.17% |
| `V0032` | `(J, TD, A, M, trace, unit)` | NGQ-DMFT | 11 | 1.18% | 4.03% | 1.67% | 4.10% |
| `V0033` | `(J, TD, A, M, trace, fixed)` | NGQ-DMFT | 11 | 1.23% | 3.85% | 1.78% | 3.67% |
| `V0034` | `(J, TD, A, M, trace, exact)` | NGQ-DMFT | 11 | 1.25% | 3.64% | 1.46% | 3.49% |
| `V0035` | `(J, TD, A, M, trace, trace)` | NGQ-DMFT | 11 | 1.22% | 5.66% | 1.21% | 6.92% |
| `V0036` | `(J, TD, A, M, trace, learned)` | NGQ-DMFT | 11 | 1.37% | 4.04% | 1.68% | 4.14% |
| `V0037` | `(J, TD, A, M, learned, unit)` | Gaussian | 10 | 1.00% | 2.33% | 0.54% | 3.57% |
| `V0038` | `(J, TD, A, M, learned, fixed)` | Gaussian | 10 | 0.99% | 2.33% | 0.52% | 3.67% |
| `V0039` | `(J, TD, A, M, learned, exact)` | Gaussian | 10 | 1.03% | 2.35% | 0.48% | 3.91% |
| `V0040` | `(J, TD, A, M, learned, trace)` | NGQ-DMFT | 11 | 1.15% | 3.05% | 1.23% | 2.58% |
