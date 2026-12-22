# Deadly Triad - DMFT

**Completing 1584 off-policy reinforcement learning configurations with high-dimensional dynamical mean-field theory (DMFT), Lean and Coq proofs, and GPU validation.**

The first block of 132 configurations (`V0001`--`V0132`, spanning both the `(J, TD, A, *, *, *)` frozen-Gaussian behavior block and the `(J, TD, B, *, *, *)` $\varepsilon$-mixture bounded importance sampling behavior block across `I`, `M`, and `T` sampling) is published here (`131/132` currently in this repository, with `V0097` following in the next update). Each configuration includes its full step-by-step LaTeX/PDF derivation, Wolfram symbolic checks, Lean 4.15 and Coq 8.20 formal proofs, 104-condition GPU validation metrics, and full verification and 16-contrast-line plots. [Finished Configurations](#finished-configurations)

The catalog covers the *deadly triad* of off-policy learning, linear function approximation, and bootstrapping. For each actor-critic configuration, the workflow derives the macroscopic mean trajectory ($\bar{X}_n^{\mathrm{macro}}$) and noise covariance matrix ($P_n^{\mathrm{macro}}$), checks the derivation with Wolfram Language, Lean 4.15, and Coq 8.20, and compares the predictions with microscopic Monte Carlo trajectories. The baseline uses $N = 10{,}000$ dimensions and $R = 10{,}000$ trajectories. [Configuration catalog](data/linear_v_1584_configurations.tsv)

- **License** [MIT](LICENSE)
- **Python** 3.10 or later. [Package metadata](pyproject.toml)

## Visual Overview

Each certified configuration ships with two high-resolution visual verification sheets covering all 104 experimental conditions: a **4-panel stratified accuracy & thermodynamic scaling summary** (`*_macro_vs_micro_verification.png`) and a **16-panel orthogonal contrast-line trajectory comparison** (`*_contrast_lines_panels.png`, solid = 10k-trajectory Micro MC, dashed = Macro DMFT).

### Representative Behavior `A` Gaussian DMFT (`V0001`: 10-Step Closed Multi-Sector Gaussian DMFT)

![V0001 Macro DMFT vs 10k-Trajectory Micro MC Verification](examples/V0001_Gaussian_DMFT/04_compute_and_curves/results/V0001_macro_vs_micro_verification.png)

![V0001 16 Orthogonal Contrast Lines](examples/V0001_Gaussian_DMFT/04_compute_and_curves/results/V0001_contrast_lines_panels.png)

### Representative Behavior `B` Mixture Gaussian DMFT (`V0067`: Pole-Free $\varepsilon$-Mixture Gaussian DMFT)

![V0067 Macro DMFT vs 10k-Trajectory Micro MC Verification](examples/V0067_Gaussian_DMFT/04_compute_and_curves/results/V0067_macro_vs_micro_verification.png)

### Representative Behavior `A` & `B` Non-Gaussian Quenched DMFT (`V0032` & `V0086`: 11-Step Emphatic-Trace NGQ-DMFT)

![V0032 Non-Gaussian Quenched DMFT vs 10k-Trajectory Micro MC Verification](examples/V0032_NonGaussian_NGQ_DMFT/04_compute_and_curves/results/V0032_macro_vs_micro_verification.png)

![V0086 Behavior B Non-Gaussian Quenched DMFT vs 10k-Trajectory Micro MC Verification](examples/V0086_NonGaussian_NGQ_DMFT/04_compute_and_curves/results/V0086_macro_vs_micro_verification.png)

## Core Contributions & Architecture

1. **Taxonomy of 1,584 Deadly Triad Configurations ([`data/linear_v_1584_configurations.tsv`](data/linear_v_1584_configurations.tsv))**:
   Systematically enumerates every valid linear-$V$ 1-step off-policy Actor-Critic algorithm formed by:
   - **Objective (`2`)**: Episodic initial-value objective `J` vs. stationary behavior objective `B`.
   - **Critic Solver (`3`)**: Semi-gradient `TD`, `G2` (GTD2), and `TC` (TDC with fast auxiliary state $y$).
   - **Behavior Policy (`4`)**: Frozen Gaussian `A`, $\varepsilon$-mixture `B`, tracking `T`, and bidirectionally coupled proximal tracking `D`.
   - **Sampling & State Multipliers (`66`)**: i.i.d. `I` (`16` multiplier pairs), continuing Markov `M` (`25` pairs), and trajectory rollout `T` (`25` pairs) over $(k_c, k_a) \in \{\texttt{unit}, \texttt{fixed}, \texttt{exact}, \texttt{trace}, \texttt{learned}\}^2$, yielding $2 \times 3 \times 4 \times 66 = 1{,}584$ distinct algorithms.

2. **Two Exact High-Dimensional DMFT Routes ([`docs/theory_tex/`](docs/theory_tex/))**:
   - **10-Step Closed Multi-Sector Gaussian DMFT (`GAUSSIAN_10_STEP`)**: Applies when multiplicative emphatic traces are absent. Derives the multi-sector MSRJD path generating functional $Z[J]$, Dirac-Fourier random-feature current split, 36-term quenched feature average, 15 collective order parameters $(H, U, Q)$ with quadratic multiplier scaling ($k_c^2 : k_c k_a : k_a^2$), saddle-point causality ($Z[0]=1$), dual Hubbard-Stratonovich decoupling, tilted Gaussian Wick contractions below the dynamic second-moment pole $v_{\mathrm{crit}} = (2\sigma_\mu^2 - \sigma_\pi^2)/2$, Stein cross-covariance $R_n = P_n A_n^\top$, batch-$B$ covariance recursion, and Gram-Frobenius subspace isometry $\|P_{ab,n}\|_F^2 = \operatorname{tr}(K_a V_{ab,n} K_b V_{ab,n}^\top)$.
   - **11-Step Non-Gaussian Single-Site Functional Annealed/Quenched DMFT (`NGQ_11_STEP`)**: Applies when Critic or Actor carries an emphatic followon trace $F_{t+1} = i(s'_t) + \gamma \rho_t F_t$. Captures Kesten multiplicative power-law tails where the cumulant generating functional loses $C^2$ differentiability at the origin ($M(2) = \gamma^2 \mathbb{E}_\mu[\rho^2] \ge 1$), pushing forward the single-site functional measure and applying the **Finite-Ensemble Quenched Cramér Horizon Operator** ($T_{\max}(R) = \ln R / I(v_2)$; formally proved in [`formal_foundations/lean_c2_horizon_theorems/`](formal_foundations/lean_c2_horizon_theorems/)).

3. **Zero-Memory-Sharing Multi-Agent Pipeline & Six Hard Gatekeepers ([`src/`](src/))**:
   - **Physical Stateless Agent Isolation (`src/core/stateless_agent.py`)**: Every agent (`34` per Gaussian config, `37` per NGQ config) executes as an isolated two-message `[system, user]` call (`shared_history_messages == 0`, `allow_locked_fallback == false`), logged with SHA-256 prompt/output digests in `00_audit/agent_isolation_manifest.json`.
   - **Gate 1 — Microscopic Equation System (`Stage 1`)**: `Agent00_MicroRLSystem` formulates the exact 6–10 microscopic equations, audited by `SymbolRegistryValidator` and `DMFTStructuralValidator`, immediately triggering an asynchronous background GPU thread (`[BG-MC]`) for 104-condition 10k-trajectory Monte Carlo precomputation while Stages 2–3 run locally.
   - **Gate 2 — Sequential Causal Derivation & Wolfram Symbolic Audit (`Stage 2`)**: Stepwise causal relay (`Step01` $\to \dots \to$ `Step10/11`) verified by anti-tautology checks and 3-point rational spot-checks (`WolframSymbolicValidator`).
   - **Gate 3A & 3B — Dual Independent Formal Verification (`Stage 3A` & `Stage 3B`)**: Every step and `MasterChain` theorem is proved with **zero `sorry`** and **zero custom axioms** in **Lean 4.15 + Mathlib** (`#print axioms` audit) and **zero `Admitted`** and **zero custom `Axiom`** in **Coq 8.20.1** (`coqc` + standalone `coqchk -silent -o`).
   - **Gate 4 — Isolated Code Synthesis & 104-Condition GPU Validation (`Stage 4`)**: Separate, non-communicating agents synthesize `micro_mc_impl.py` and `macro_dmft_impl.py`, passing AST locking, physics invariant audits, 4-environment FP64 smoke tests, and Pre-SSH statistical consistency checks before executing all **7 orthogonal suites (104 conditions, 16 contrast lines)** on GPU with a strict `< 10.0%` Global-$C^2$ median error circuit-breaker.
   - **Gate 5 — Locked Formula-Slot PDF Compilation (`Stage 5`)**: Compiles a zero-prose, formula-complete derivation sheet via local `pdflatex`.

## Repository Layout

```text
./
├── README.md                              # Project documentation
├── LICENSE                                # MIT License
├── pyproject.toml                         # Package metadata (`src/` layout & CLI entry points)
├── requirements.txt                       # Python dependencies
├── bin/
│   ├── dmft-derive                        # Single-config derivation & verification CLI
│   └── dmft-pool                          # Multi-server / multi-GPU auto-claiming cluster supervisor
├── configs/
│   ├── workflow_config.yaml               # Portable public workflow configuration (env-var & relative-path ready)
│   ├── deadly_triad_grid.yaml             # 7-suite, 104-condition experimental grid & 16 contrast lines (CL01..CL16)
│   └── gpu_pool_servers.example.json      # Template for multi-node GPU pool registration
├── data/
│   ├── README.md                          # Documentation of the 1,584-configuration taxonomy
│   ├── linear_v_1584_configurations.tsv   # Canonical catalog of all 1,584 Deadly Triad RL configurations
│   └── v0001_v0132_certified_benchmark.csv # Summary metrics across all 132 certified configurations
├── docs/
│   └── theory_tex/                        # Modular LaTeX sheets for 10-step Gaussian DMFT, 11-step NGQ-DMFT & C^2 theorems
├── formal_foundations/
│   ├── coq_foundations/                   # Shared Coq 8.20 Gaussian (`V0001DMFT`) & Emphatic (`V0032Base`) foundations
│   ├── lean_workspace/                    # Shared Lean 4.15 + Mathlib `DMFTFoundations.lean` workspace
│   └── lean_c2_horizon_theorems/          # Lean 4 proof of the Origin C^2 Non-Differentiability & Cramér Horizon Theorem
├── scripts/
│   └── build_formal_foundations.sh        # One-command builder for Coq 8.20 & Lean 4.15 foundations
├── src/
│   ├── __init__.py
│   ├── run_workflow.py                    # 6-stage single-configuration orchestrator
│   ├── dmft_pool_runner.py                # Dynamic multi-server / multi-GPU work-stealing supervisor
│   ├── agents/                            # Isolated stateless LLM derivation, proof, compute, and LaTeX agents
│   ├── core/                              # Catalog parser, C^2 theory calculator, config loader, GPU pool & SSH orchestrator
│   ├── schemas/                           # Master symbol registry & step contracts
│   ├── templates/                         # Locked Micro-MC, Macro-DMFT, and 104-cell GPU runner skeletons
│   └── validators/                        # Symbol, Structural, Wolfram, Lean 4, Coq 8.20, PyTorch FP64, and PDF gatekeepers
├── examples/
│   ├── README.md                          # Artifact specification & 132-configuration certified error table
│   └── V0001_Gaussian_DMFT/ .. V0132_Gaussian_DMFT/
└── tests/
    └── test_repository_integrity.py       # Offline integrity, catalog, validator, English-only & secret-hygiene tests
```

## Installation & Setup

### 1. Python Environment

```bash
python3 -m venv .venv
source .venv/bin/activate
pip install -r requirements.txt
pip install -e .
```

### 2. Formal Verification & Typesetting Toolchains

To execute full local formal verification and PDF compilation (Stages 3A, 3B, and 5), ensure the following tools are available on your `PATH` (automatically discovered when set to `"auto"` in [`configs/workflow_config.yaml`](configs/workflow_config.yaml)):

- **Lean 4 (`v4.15.0`) + Lake**: Install via `elan` (`leanprover/lean4:v4.15.0`).
- **Coq (`8.20.x`)**: Provides `coqc` and standalone kernel checker `coqchk` (via Coq Platform `8.20` or `opam`).
- **LaTeX (`pdflatex`)**: TeX Live / MacTeX with AMS math packages.
- **WolframScript *(optional)***: Uses commercial `wolframscript` when present on `PATH`, and automatically falls back to the built-in deterministic Wolfram `.wls` symbolic kernel in `src/validators/wolfram_validator.py`.

Compile the shared Coq 8.20 and Lean 4.15 foundational libraries once:

```bash
bash scripts/build_formal_foundations.sh
```

### 3. API & Optional Remote GPU Configuration

Set the API key in your shell. For remote GPU runs, also set the SSH host, port, user, and password for your node. Replace the example values before running the workflow. You can also set these values in the gitignored `configs/workflow_config.local.yaml` override.

```bash
export DMFT_LLM_BASE_URL="https://api.deepseek.com"
export DMFT_LLM_API_KEY="<AGENTS APIKEY>"

# Optional: remote CUDA GPU node for 104-condition 10k x 10k evaluation
export DMFT_SSH_HOST="<SERVERNAME>"
export DMFT_SSH_PORT="22"
export DMFT_SSH_USER="your-ssh-user"
export DMFT_SSH_PASSWORD="<SERVERPASSWORD>"
```

## Quickstart & CLI Usage

### 1. Derive & Verify a Single RL Configuration (`V0001`–`V1584`)

```bash
# Write new results to a separate working directory.
run_dir="$(mktemp -d)"

# Gaussian route, including remote GPU validation
./bin/dmft-derive V0001 --output-dir "$run_dir/V0001"

# Emphatic-trace route, local derivation, formal checks, and PDF only
./bin/dmft-derive V0032 --output-dir "$run_dir/V0032" --skip-remote-gpu

# Resume V0032 with GPU validation using the checkpoints from the previous command.
./bin/dmft-derive V0032 --output-dir "$run_dir/V0032" --from-stage 4
```

### 2. Multi-Server / Multi-GPU Continuous Cluster Execution

Configure `.cluster_state/gpu_pool_servers.json` modeled on [`configs/gpu_pool_servers.example.json`](configs/gpu_pool_servers.example.json), probe per-card FP64 readiness, and run work-stealing batch derivation across a configuration range:

```bash
# Probe & self-test all configured GPU cards
./bin/dmft-pool --probe-only

# Auto-claim and certify a range of configurations with a 10% accuracy circuit-breaker
./bin/dmft-pool --start V0133 --end V0198 \
  --skip-completed \
  --resume-verified-stages \
  --concurrent-configs 9 \
  --agents-per-config 4 \
  --max-error-tolerance-pct 10.0
```

### 3. Run Offline Repository & Validator Integrity Tests

```bash
python3 -m unittest discover -s tests -v
```

## Seven Orthogonal Experimental Suites (104 Conditions, 16 Contrast Lines)

The baseline uses $S = 128$ states, $T = 1{,}000$ transitions, $N = 10{,}000$ random features, and $R = 10{,}000$ independent trajectories. Suite 7 varies the feature dimension to test finite-width scaling and rank collapse. [Experimental grid](configs/deadly_triad_grid.yaml)

| Suite | Cells | Physical Hypothesis & Experimental Design |
| --- | :---: | --- |
| **`S1_EnvFeature_4x4`** | 16 | Full-factorial baseline across 4 environments (`E1` long-range, `E2` bimodal local, `E3+`/`E3-` asymmetric bottlenecks) $\times$ 4 feature families (`G` Gaussian, `K` skewed Gamma-4, `H` compact local hat, `S` sparse ternary) in the Global-$C^2$ regime. |
| **`S2_CrossEnv_TriadArchetypes_4x5`** | 20 | 4 environments $\times$ 5 escalating Deadly Triad archetypes (`A1` near-on-policy $\to$ `A5` online $B=1$ dual-pole extreme triad). |
| **`S3_CrossFeature_PhaseBoundary_4x3`** | 12 | Feature universality across the analytical $C^2$ phase boundary $\gamma_{\mathrm{crit}}(\Delta m = 0.30) = 0.9345$ in bimodal `E2`. |
| **`S4_Gamma_And_Batch_Sweeps`** | 14 | 8-point bootstrapping discount sweep $\gamma \in [0.75, 0.995]$ + 6-point batch fan-compression sweep $B \in \{1, 2, 5, 10, 25, 50\}$ at constant sample budget $T = 1{,}000$. |
| **`S5_BehaviorMismatch_Mean_And_Sigma`** | 16 | 7-point policy mean gap $\Delta m \in [0.00, 0.90]$ + 9-point bidirectional $\sigma_\pi \in [0.55, 1.60]$ sweep crossing the narrow-behavior pole $\sigma_\pi = \sqrt{2}\sigma_\mu$. |
| **`S6_StepSize_And_Timescale_Imbalance`** | 12 | 7-point Actor/Critic step-size ratio $\eta_\pi / \eta_w \in [0.02, 3.33]$ + 5-point joint learning-rate ceiling sweep. |
| **`S7_LowDim_Scaling_And_RankCollapse`** | 14 | 7-point finite-width $\mathcal{O}(1/\sqrt{N})$ thermodynamic convergence ($N = 16 \to 10{,}000$) + 7-point underparameterized rank-collapse bottleneck ($N \le S = 128$). |

## Finished Configurations & GitHub Release Artifacts

The `V0001`--`V0132` release block spans 96 configurations on the 10-step Gaussian DMFT route and 36 emphatic-trace configurations on the 11-step Non-Gaussian Quenched DMFT (NGQ-DMFT) route across all `(J, TD, A, *, *, *)` (`V0001`--`V0066`) and `(J, TD, B, *, *, *)` (`V0067`--`V0132`) algorithms over `I`, `M`, and `T` sampling (`131/132` certified examples are committed in `examples/`, with `V0097` to be added upon completion).

- **Tracked directly in this Git repository (`examples/`)**: Complete microscopic equations (`.json`/`.tex`), step-by-step Wolfram symbolic derivations (`.wls`/`.json`/`.tex`), full Lean 4.15 and Coq 8.20 formal proof modules and kernel verification logs, compiled LaTeX/PDF derivation sheets, GPU compute implementations (`micro_mc_impl.py`, `macro_dmft_impl.py`), 104-condition quantitative metric tables (`.csv`), and all high-resolution verification and 16-contrast-line figures (`.png`).
- **Distributed via [GitHub Releases](https://github.com/LichanghengXJTU/Deadly-Triad-DMFT/releases)**: The large compressed full-horizon macro/micro numerical curve archives (`*_macro_micro_averaged_curves.json.gz`, ~330 MB total across `V0001`--`V0132`) are attached as release tarballs with SHA-256 checksums so the Git repository stays fast to clone while keeping every raw trajectory curve reproducible.

Suite 1 crosses four environments (`E1`, `E2`, `E3+`, `E3-`) with four random feature families (`G`, `K`, `H`, `S`). The table summarizes all 131 certified configurations currently in `examples/` using each configuration's median relative error over those 16 conditions. [Per-configuration results](examples/README.md) · [Benchmark CSV](data/v0001_v0132_certified_benchmark.csv)

| Observable and relative error metric | Range across certified configurations | Median across certified configurations |
| --- | ---: | ---: |
| Mean dynamics, L2 | 0.19%--1.37% | 0.62% |
| Noise covariance, Frobenius | 1.87%--5.66% | 2.62% |
| Critic norm $E[\lVert w_t\rVert_2]$, L2 | 0.05%--5.00% | 0.66% |
| Critic RMS $\sqrt{E[\lVert w_t\rVert_2^2]}$, L2 | 0.05%--1.38% | 0.19% |
| Actor RMS $\sqrt{E[\lVert \theta_t^\pi\rVert_2^2]}$, L2 | 0.26%--11.67% | 0.45% |
| Discounted return $J_{1000}(\pi_t)$, L2 | 0.02%--0.07% | 0.03% |

## Citation

Use the following citation for the project, its 1,584-configuration catalog, or its Lean and Coq formalizations.

```bibtex
@software{li2026deadlytriaddmft,
  author       = {Li, Enhui},
  title        = {{Deadly Triad - DMFT}: Completing 1584 Off-Policy Reinforcement Learning Configurations with Dynamical Mean-Field Theory, Formal Proofs, and GPU Validation},
  year         = {2026},
  version      = {3.3.0},
  license      = {MIT}
}
```

## License

Released under the [MIT License](LICENSE).
