# Deadly Triad - DMFT

**Completing 1584 off-policy reinforcement learning configurations with high-dimensional dynamical mean-field theory (DMFT), Lean and Coq proofs, and GPU validation.**

The first block of 132 configurations (`V0001`--`V0132`, spanning both the `(J, TD, A, *, *, *)` frozen-Gaussian behavior block and the `(J, TD, B, *, *, *)` $\varepsilon$-mixture bounded importance sampling behavior block across `I`, `M`, and `T` sampling) is published in full (`132/132` certified). Each configuration includes its full step-by-step LaTeX/PDF derivation, Wolfram symbolic checks, Lean 4.15 and Coq 8.20 formal proofs, and a 104-condition GPU comparison between the macroscopic theory and $R = 10{,}000$ microscopic trajectories, with every one of the 104 conditions plotted. [Finished Configurations](#finished-configurations--github-release-artifacts)

The catalog covers the *deadly triad* of off-policy learning, linear function approximation, and bootstrapping. For each actor-critic configuration, the workflow derives the macroscopic mean trajectory ($\bar{X}_n^{\mathrm{macro}}$) and noise covariance matrix ($P_n^{\mathrm{macro}}$), checks the derivation with Wolfram Language, Lean 4.15, and Coq 8.20, and compares the predictions with microscopic Monte Carlo trajectories. The baseline uses $N = 10{,}000$ dimensions and $R = 10{,}000$ trajectories. [Configuration catalog](data/linear_v_1584_configurations.tsv)

- **License** [MIT](LICENSE)
- **Python** 3.10 or later. [Package metadata](pyproject.toml)

## Results at a Glance

| | Value |
| --- | ---: |
| Certified configurations | 132 (96 Gaussian DMFT, 36 Non-Gaussian Quenched DMFT) |
| Experimental conditions compared | 13,728 (132 configurations $\times$ 104 conditions) |
| Median mean-dynamics L2 error (valid window) | 0.44% |
| Median noise-covariance Frobenius error (valid window) | 4.40% |
| Median discounted-return L2 error (valid window) | 0.04% |
| Conditions beyond the quenched Cramér horizon (gray shading) | 720 (18 Behavior `A` emphatic-trace configurations) |
| Conditions beyond the Gaussian second-moment pole (pink shading) | 1,166 (66 Behavior `A` configurations) |
| Half-split self-discrepancy of the micro simulation, before vs. beyond the quenched horizon | 4.65% vs. 9.08% median; 37.81% median peak |

The valid window is $t \le T_{\max}$ when a $T_{\max}$ exists and the full horizon $T = 1{,}000$ otherwise. The figures use two shadings. Gray marks the quenched Cramér horizon, a theorem-backed limit beyond which finite-ensemble averages are carried by rare trajectories and no deterministic theory can track them; locating it is a contribution of this work. Pink marks the Gaussian second-moment pole of the behavior importance weight, beyond which the off-policy update has unbounded variance and the closed Gaussian prediction diverges by construction. [Shaded Regions](#shaded-regions-quenched-horizon-and-gaussian-pole)

## Two Dynamical Mean-Field Theory Routes

Every configuration is a linear actor-critic system with parameters $X_n = (w_n, \theta_n^\pi, \dots)$ in $N = 10{,}000$ random features, updated from mini-batches of $B$ transitions with importance ratio $\rho = \pi/\mu$. As $N \to \infty$, the high-dimensional stochastic dynamics reduce to a closed set of macroscopic equations on an $S$-dimensional state space ($S = 128$). The workflow selects one of two derivation routes from the configuration tuple. [Theory sheets](docs/theory_tex/README.md)

### Route 1: 10-Step Closed Gaussian DMFT (`GAUSSIAN_10_STEP`, 96 configurations)

Used whenever no multiplicative emphatic trace is present. The derivation runs: (1) multi-sector MSRJD path generating functional $Z[J]$; (2) Dirac-delta embedding of the update rules; (3) Fourier representation and random-feature current split; (4) quenched Gaussian feature average (36-term bilinear action); (5) collective order parameters $(H, U, Q)$ with $k_c^2 : k_c k_a : k_a^2$ multiplier scaling; (6) conjugate multipliers and the three-part macroscopic action; (7) saddle point with causality $Z[0] = 1$; (8) dual Hubbard-Stratonovich decoupling into effective Langevin dynamics; (9) tilted Gaussian Wick contractions; (10) closed macroscopic evolution. The result is two core equations:

**(I) Mean dynamics**

```math
\bar{X}_{n+1}^{\mathrm{macro}} = \bar{X}_n^{\mathrm{macro}} + \bar{b}_n\!\left(\bar{m}_n^{\mathrm{macro}}, C_n^{\mathrm{macro}}\right)
```

**(II) Noise covariance**

```math
P_{n+1}^{\mathrm{macro}} = (I + A_n)\,P_n^{\mathrm{macro}}\,(I + A_n)^{\top} + \Sigma_{n}^{\mathrm{step}}, \qquad A_n = \nabla_{\bar{X}}\,\bar{b}_n,
```

where $`\bar{b}_n`$ is the expected per-sample update under the Gaussian field law $`\mathcal{N}(\bar{m}_n^{\mathrm{macro}}, C_n^{\mathrm{macro}})`$, $`\Sigma_n^{\mathrm{step}}`$ is the batch-$`B`$ per-step gradient-noise covariance, and $`P_n^{\mathrm{macro}} = \operatorname{Cov}\!\big(\sqrt{N}(X_n - \bar{X}_n)\big)`$ is evaluated on the $`S`$-dimensional Gram subspace through $`\lVert P_{ab,n}\rVert_F^2 = \operatorname{tr}(K_a V_{ab,n} K_b V_{ab,n}^{\top})`$. Nonlinear observables such as $`E[\lVert X_n \rVert_2]`$ and $`E[J(\pi_n)]`$ are integrated over the full Gaussian field law, not evaluated at the mean.

The off-policy weight enters through $\mathbb{E}[\rho^2 \mid \tau] = \frac{\sigma_\mu^2}{\sigma_\pi\sqrt{h}}\, e^{\tau^2/h}$ with $h = 2\sigma_\mu^2 - \sigma_\pi^2$ and mean gap $\tau = m_\mu - m_\pi$. Its Gaussian average is finite only while the gap variance stays below the pole $v_{\mathrm{crit}} = h/2$. Behavior `A` (frozen Gaussian behavior) can reach this pole at a time $T_{\max}$, shown in pink in the figures; when $\sigma_\pi^2 \ge 2\sigma_\mu^2$ the pole is present from the first step ($T_{\max} = 0$). Behavior `B` mixes the target into the behavior policy, $\mu = (1 - \varepsilon)\pi + \varepsilon\mu_0$ with $\varepsilon = 0.25$, which bounds $\rho \le 1/(1-\varepsilon) = 4/3$ and removes this pole entirely.

### Route 2: 11-Step Non-Gaussian Quenched DMFT (`NGQ_11_STEP`, 36 configurations)

Used when the critic or actor multiplier is an emphatic follow-on trace, $F_{t+1} = i(s'_t) + \gamma\,\rho_t F_t$. This is a Kesten multiplicative recursion with moment function $M(p) = \gamma^p\, \mathbb{E}_\mu[\rho^p]$. The first moment is always contracting ($M(1) = \gamma < 1$), but the second moment can be expanding ($M(2) > 1$). In that case the trace has a power-law tail with index $\kappa \in (1, 2)$: its mean is finite, its variance is infinite, and its characteristic exponent behaves like $\Psi_\infty(k) = -c\,\lvert k \rvert^{\kappa}$ near the origin. It is $C^1$ but not $C^2$, so no Gaussian closure with a finite covariance exists.

The 11-step route therefore propagates the full single-site functional measure instead of two moments. Its stages are: (1) Markov/rollout path functional with the trace sector; (2) multi-constraint Dirac embedding including the Kesten recursion; (3) multi-step Fourier split; (4) trace-modulated quenched feature average; (5) trace-modulated collective order parameters; (6) weighted three-part macroscopic action; (7) causal MSRJD stationarity on the kernel span; (8) conditional Hubbard-Stratonovich transform and Non-Gaussian functional push-forward; (9) compact-support log-importance pole elimination; (10) Frechet mean and covariance evolution of the functional measure; (11) quenched quantile functional on $Q$ particles with quantile-tempered weights, Gram-Frobenius isometry, and the horizon

$$
T_{\max}(R) = \frac{\ln R}{I(v_2)}, \qquad I(v_2) = N_{\mathrm{act}}\!\left[\tfrac{1}{2}\ln\!\frac{2\sigma_\mu^2 - \sigma_\pi^2}{\sigma_\pi^2} - \frac{\sigma_\mu^2 - \sigma_\pi^2}{2\sigma_\mu^2 - \sigma_\pi^2}\right] + \frac{2\sigma_\mu^2\,\lVert m_\mu - m_\pi\rVert_2^2}{(2\sigma_\mu^2 - \sigma_\pi^2)^2}.
$$

The horizon is independent of the feature width $N$. For the benchmark $(\sigma_\mu, \sigma_\pi, \tau, \gamma, R) = (1.0, 0.8, 0.30, 0.995, 10^4)$ it equals 44 steps. This is the **Origin $C^2$ Non-Differentiability & Finite-Ensemble Quenched Cramér Horizon Theorem**, stated in [`docs/theory_tex/nongaussian_11step_and_c2_theorems/`](docs/theory_tex/nongaussian_11step_and_c2_theorems/) and proved in Lean 4 in [`formal_foundations/lean_c2_horizon_theorems/`](formal_foundations/lean_c2_horizon_theorems/).

## Shaded Regions: Quenched Horizon and Gaussian Pole

Every figure shades $t > T_{\max}$. The two colors mark different phenomena and should be read differently.

| Shading | Origin of $T_{\max}$ | What happens beyond $T_{\max}$ | Conditions |
| --- | --- | --- | ---: |
| **Gray** | Quenched Cramér horizon $T_{\max}(R) = \ln R / I(v_2)$ of a supercritical emphatic trace ($M(2) > 1$, Route 2); median 44 steps | The micro dynamics keep running, but their finite-ensemble averages are carried by rare trajectories and stop being reproducible. The theory predicts *when* this starts. | 720 |
| **Pink** | Gaussian second-moment pole of the behavior importance weight: the gap variance reaches $v_{\mathrm{crit}} = (2\sigma_\mu^2 - \sigma_\pi^2)/2$, or $\sigma_\pi^2 \ge 2\sigma_\mu^2$ from the start ($T_{\max} = 0$, 132 conditions) | $\mathbb{E}[\rho^2]$ diverges, so the importance-weighted update has unbounded variance and the off-policy algorithm itself becomes unstable. The closed Gaussian prediction diverges at $T_{\max}$ as expected, and both sides lose meaning there. | 1,166 |

Both kinds occur only in Behavior `A`. Gray appears in the 18 Behavior `A` emphatic-trace configurations, and pink appears in all 66 Behavior `A` configurations. Behavior `B` bounds $\rho \le 4/3$ and has neither. All accuracy statistics in this README are computed over $t \le T_{\max}$.

### Gray: the quenched Cramér horizon

Step 3 of the proof (the Cramér-Legendre rate $I(v_2)$) gives $R\,e^{-t\,I(v_2)} < 1 \iff t > T_{\max}(R)$. Past the horizon, fewer than one of the $R$ trajectories is expected to realize the large-deviation event that controls the second moment. The empirical covariance is then set by whichever rare trajectories happen to be sampled, so it is not self-averaging, and a second independent batch of 10,000 trajectories would produce a different curve. Step 4 of the proof turns this into a floor for *any* deterministic prediction $P$, compared against two independent ensembles $P^{(1)}, P^{(2)}$:

$$
\max_{j \in \{1,2\}} \frac{\lVert P - P^{(j)}\rVert_F}{\lVert P^{(j)}\rVert_F} \;\ge\; \frac{\lVert P^{(1)} - P^{(2)}\rVert_F}{\lVert P^{(1)}\rVert_F + \lVert P^{(2)}\rVert_F}.
$$

Each microscopic run splits its 10,000 trajectories into two disjoint halves and records the half-split discrepancy $\tfrac{1}{2}\lVert \widehat{P}_A - \widehat{P}_B\rVert_F / \lVert \widehat{P}\rVert_F$ at every checkpoint:

| Window (gray conditions unless noted) | Micro half-split self-discrepancy, median (p75) | Macro DMFT error over the window, median |
| --- | ---: | ---: |
| Conditions without any $T_{\max}$ (full $T = 1{,}000$), for reference | 3.63% (5.10%) | noise 4.08%, dynamics 0.37% |
| $t \le T_{\max}(R)$ | 4.65% (8.16%) | noise 5.71%, dynamics 2.22% |
| $t > T_{\max}(R)$ | 9.08% (94.09%) | beyond the horizon (bound above) |
| Peak over $t > T_{\max}(R)$ | 37.81% (99.79%) | |

Left of $T_{\max}(R)$, the macroscopic theory matches the simulation to within the simulation's own reproducibility. Right of it, the simulation stops agreeing with itself: in a quarter of the conditions the two halves differ by more than 94%. The theory predicts the left side, locates the boundary in advance, and proves that the right side is out of reach for any deterministic description.

### Pink: the Gaussian second-moment pole

The pink time is the first step at which the macroscopic gap variance reaches $v_{\mathrm{crit}}$ (median 277 steps across the 1,166 conditions). It is a property of the frozen-behavior importance weight, not a finite-ensemble effect. Beyond it the update variance is unbounded, and the micro simulation's two halves differ by 34.95% (median) versus 5.36% before the pole. The comparison is therefore restricted to $t \le T_{\max}$, where the macro DMFT errors are 1.12% (dynamics) and 5.49% (noise covariance) at the median.

## Visual Overview

Each certified configuration ships with two kinds of all-condition figures. Every condition shows seven observables: critic norm $E[\lVert w_t\rVert_2]$, critic RMS $\sqrt{E[\lVert w_t\rVert_2^2]}$, actor norm $E[\lVert\theta_t^\pi\rVert_2]$, actor RMS $\sqrt{E[\lVert\theta_t^\pi\rVert_2^2]}$, target return $J(\pi_t)$, behavior return $J(\mu_t)$, and maximal policy variance $\max_s \mathrm{Var}[m_{\pi,t}(s)]$. Solid lines are the 10,000-trajectory microscopic Monte Carlo average and dashed lines are the macroscopic DMFT prediction. Gray and pink shading follow [the convention above](#shaded-regions-quenched-horizon-and-gaussian-pole). Each condition lists its dynamics L2, noise-covariance Frobenius, and return L2 relative errors over $t \le T_{\max}$.

- **104-condition atlas (in this repository)**: `examples/<Vxxxx>_*/04_compute_and_curves/results/<Vxxxx>_all_conditions_atlas.png`, one compact panel per condition grouped by suite, with the seven observables overlaid after scaling each to its own range. All 132 atlases are linked from [`examples/README.md`](examples/README.md).
- **Seven per-suite figures (GitHub Release)**: one higher-resolution figure per suite and configuration (924 figures), in which every condition has seven separate axes in physical units plus an error box.

The gallery below shows the seven per-suite figures for `V0001` (Route 1, Behavior `A`, independent sampling) and `V0032` (Route 2, Markov sampling with an emphatic critic trace).

<details open>
<summary><b>S1</b> Environment x Feature Family (16 conditions)</summary>

![V0001 S1](docs/figures/V0001_S1_env_x_feature.png)
![V0032 S1](docs/figures/V0032_S1_env_x_feature.png)

</details>

<details open>
<summary><b>S2</b> Environment x Deadly-Triad Archetype (20 conditions)</summary>

![V0001 S2](docs/figures/V0001_S2_env_x_triad_archetype.png)
![V0032 S2](docs/figures/V0032_S2_env_x_triad_archetype.png)

</details>

<details>
<summary><b>S3</b> Feature Family Across the C2 Phase Boundary (12 conditions)</summary>

![V0001 S3](docs/figures/V0001_S3_feature_x_phase_boundary.png)
![V0032 S3](docs/figures/V0032_S3_feature_x_phase_boundary.png)

</details>

<details>
<summary><b>S4</b> Discount and Batch-Size Sweeps (14 conditions)</summary>

![V0001 S4](docs/figures/V0001_S4_gamma_and_batch.png)
![V0032 S4](docs/figures/V0032_S4_gamma_and_batch.png)

</details>

<details>
<summary><b>S5</b> Behavior Mismatch: Mean Gap and Policy Width (16 conditions)</summary>

![V0001 S5](docs/figures/V0001_S5_behavior_mismatch.png)
![V0032 S5](docs/figures/V0032_S5_behavior_mismatch.png)

</details>

<details>
<summary><b>S6</b> Actor/Critic Step-Size Ratio and Learning Rate (12 conditions)</summary>

![V0001 S6](docs/figures/V0001_S6_step_size_and_timescale.png)
![V0032 S6](docs/figures/V0032_S6_step_size_and_timescale.png)

</details>

<details>
<summary><b>S7</b> Finite-Width Scaling and Rank Collapse (14 conditions)</summary>

![V0001 S7](docs/figures/V0001_S7_finite_width_and_rank.png)
![V0032 S7](docs/figures/V0032_S7_finite_width_and_rank.png)

</details>

## Accuracy Across All 104 Conditions

Statistics pool every condition of all 132 configurations over the valid window $t \le T_{\max}$ (gray or pink shading excluded). The 132 conditions with $T_{\max} = 0$ have no valid window and are excluded. Shares count conditions with error $\le 10\%$. [Per-configuration and per-suite medians](data/v0001_v0132_suite_summary.csv) · [Aggregation script](scripts/summarize_all_conditions.py)

| Route | Conditions | Mean dynamics L2: median / p90 / share | Noise covariance Frobenius: median / p90 / share | Discounted return L2: median / p90 / share |
| --- | ---: | ---: | ---: | ---: |
| All | 13,596 | 0.44% / 1.76% / 98.9% | 4.40% / 8.61% / 94.6% | 0.04% / 0.24% / 99.7% |
| Gaussian DMFT | 9,888 | 0.33% / 1.31% / 99.9% | 4.28% / 8.65% / 94.9% | 0.04% / 0.34% / 99.6% |
| Non-Gaussian Quenched DMFT | 3,708 | 0.92% / 3.44% / 96.0% | 4.71% / 8.31% / 93.7% | 0.03% / 0.12% / 100.0% |

| Suite | Conditions | Mean dynamics L2: median / p90 | Noise covariance Frobenius: median / p90 | Discounted return L2: median / p90 | Gray / pink conditions |
| --- | ---: | ---: | ---: | ---: | ---: |
| S1 Environment x feature | 2,112 | 0.59% / 1.33% | 2.73% / 5.94% | 0.03% / 0.08% | 0 / 81 |
| S2 Environment x triad archetype | 2,640 | 0.76% / 5.09% | 3.76% / 8.91% | 0.06% / 1.29% | 144 / 293 |
| S3 Feature x phase boundary | 1,584 | 0.56% / 1.60% | 2.55% / 5.93% | 0.04% / 0.89% | 144 / 72 |
| S4 Discount and batch sweeps | 1,848 | 0.28% / 1.10% | 6.07% / 9.30% | 0.03% / 0.10% | 162 / 140 |
| S5 Behavior mismatch | 1,980 | 0.27% / 0.89% | 5.58% / 8.99% | 0.03% / 0.08% | 144 / 278 |
| S6 Step size and timescale | 1,584 | 0.35% / 0.99% | 5.15% / 9.01% | 0.03% / 0.14% | 0 / 176 |
| S7 Finite width and rank | 1,848 | 0.79% / 1.75% | 3.11% / 9.61% | 0.04% / 0.12% | 126 / 126 |

The Suite 1 medians of each individual configuration are tabulated in [`examples/README.md`](examples/README.md) and [`data/v0001_v0132_certified_benchmark.csv`](data/v0001_v0132_certified_benchmark.csv).

## Core Contributions & Architecture

1. **Taxonomy of 1,584 Deadly Triad Configurations ([`data/linear_v_1584_configurations.tsv`](data/linear_v_1584_configurations.tsv))**:
   Systematically enumerates every valid linear-$V$ 1-step off-policy Actor-Critic algorithm formed by:
   - **Objective (`2`)**: Episodic initial-value objective `J` vs. stationary behavior objective `B`.
   - **Critic Solver (`3`)**: Semi-gradient `TD`, `G2` (GTD2), and `TC` (TDC with fast auxiliary state $y$).
   - **Behavior Policy (`4`)**: Frozen Gaussian `A`, $\varepsilon$-mixture `B`, tracking `T`, and bidirectionally coupled proximal tracking `D`.
   - **Sampling \& State Multipliers (`66`)**: i.i.d. `I` (`16` multiplier pairs), continuing Markov `M` (`25` pairs), and trajectory rollout `T` (`25` pairs) over $(k_c, k_a) \in \{\texttt{unit}, \texttt{fixed}, \texttt{exact}, \texttt{trace}, \texttt{learned}\}^2$, yielding $2 \times 3 \times 4 \times 66 = 1{,}584$ distinct algorithms.

2. **Two DMFT Routes with a Proven Predictability Horizon ([`docs/theory_tex/`](docs/theory_tex/))**: The closed Gaussian route and the Non-Gaussian quenched route described [above](#two-dynamical-mean-field-theory-routes), together with the $C^2$ non-differentiability and quenched Cramér horizon theorem that locates $T_{\max}$.

3. **Zero-Memory-Sharing Multi-Agent Pipeline \& Six Hard Gatekeepers ([`src/`](src/))**:
   - **Physical Stateless Agent Isolation (`src/core/stateless_agent.py`)**: Every agent (`34` per Gaussian config, `37` per NGQ config) executes as an isolated two-message `[system, user]` call (`shared_history_messages == 0`, `allow_locked_fallback == false`), logged with SHA-256 prompt/output digests in `00_audit/agent_isolation_manifest.json`.
   - **Gate 1 — Microscopic Equation System (`Stage 1`)**: `Agent00_MicroRLSystem` formulates the exact 6–10 microscopic equations, audited by `SymbolRegistryValidator` and `DMFTStructuralValidator`, immediately triggering an asynchronous background GPU thread (`[BG-MC]`) for 104-condition 10k-trajectory Monte Carlo precomputation while Stages 2–3 run locally.
   - **Gate 2 — Sequential Causal Derivation \& Wolfram Symbolic Audit (`Stage 2`)**: Stepwise causal relay (`Step01` $\to \dots \to$ `Step10/11`) verified by anti-tautology checks and 3-point rational spot-checks (`WolframSymbolicValidator`).
   - **Gate 3A \& 3B — Dual Independent Formal Verification (`Stage 3A` \& `Stage 3B`)**: Every step and `MasterChain` theorem is proved with **zero `sorry`** and **zero custom axioms** in **Lean 4.15 + Mathlib** (`#print axioms` audit) and **zero `Admitted`** and **zero custom `Axiom`** in **Coq 8.20.1** (`coqc` + standalone `coqchk -silent -o`).
   - **Gate 4 — Isolated Code Synthesis \& 104-Condition GPU Validation (`Stage 4`)**: Separate, non-communicating agents synthesize `micro_mc_impl.py` and `macro_dmft_impl.py`, passing AST locking, physics invariant audits, 4-environment FP64 smoke tests, and Pre-SSH statistical consistency checks before executing all **7 orthogonal suites (104 conditions, 16 contrast lines)** on GPU with a strict `< 10.0%` Global-$C^2$ median error circuit-breaker.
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
│   ├── v0001_v0132_certified_benchmark.csv # Per-configuration certification and Suite 1 metrics
│   └── v0001_v0132_suite_summary.csv      # Per-configuration x per-suite medians over all 104 conditions
├── docs/
│   ├── figures/                           # README gallery: seven per-suite figures for V0001 and V0032
│   └── theory_tex/                        # Modular LaTeX sheets for 10-step Gaussian DMFT, 11-step NGQ-DMFT & C^2 theorems
├── formal_foundations/
│   ├── coq_foundations/                   # Shared Coq 8.20 Gaussian (`V0001DMFT`) & Emphatic (`V0032Base`) foundations
│   ├── lean_workspace/                    # Shared Lean 4.15 + Mathlib `DMFTFoundations.lean` workspace
│   └── lean_c2_horizon_theorems/          # Lean 4 proof of the Origin C^2 Non-Differentiability & Cramér Horizon Theorem
├── scripts/
│   ├── build_formal_foundations.sh        # One-command builder for Coq 8.20 & Lean 4.15 foundations
│   ├── render_all_conditions_atlas.py     # 104-condition atlas and seven per-suite figures per configuration
│   ├── summarize_all_conditions.py        # All-condition accuracy and predictability-horizon statistics
│   ├── export_certified_benchmark_summary.py # Certified benchmark CSV and examples/README.md table
│   ├── audit_static_examples.py           # Static and quantitative audit of every certified example
│   └── rebuild_derivation_pdfs.py         # Rebuilds derivation PDFs from certified formula slots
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
│   ├── README.md                          # Per-configuration table with links to all 132 atlases
│   └── V0001_Gaussian_DMFT/ .. V0132_Gaussian_DMFT/
│       ├── 00_audit/                      # Agent isolation and workflow run manifests
│       ├── 01_microscopic_equations/      # Microscopic RL equation system (.json/.tex)
│       ├── 02_math_and_wolfram/           # Step-by-step derivation (.tex), Wolfram checks (.wls/.json)
│       ├── 03_formal_verification/        # Lean 4.15 and Coq 8.20 proofs and kernel logs
│       ├── 04_compute_and_curves/         # Micro-MC and Macro-DMFT code, 104-condition metrics (.csv), figures (.png)
│       └── 05_pdf_derivation/             # Compiled derivation PDF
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

| Suite | Cells | Physical Hypothesis \& Experimental Design |
| --- | :---: | --- |
| **`S1_EnvFeature_4x4`** | 16 | Full-factorial baseline across 4 environments (`E1` long-range, `E2` bimodal local, `E3+`/`E3-` asymmetric bottlenecks) $\times$ 4 feature families (`G` Gaussian, `K` skewed Gamma-4, `H` compact local hat, `S` sparse ternary) in the Global-$C^2$ regime. |
| **`S2_CrossEnv_TriadArchetypes_4x5`** | 20 | 4 environments $\times$ 5 escalating Deadly Triad archetypes (`A1` near-on-policy $\to$ `A5` online $B=1$ dual-pole extreme triad). |
| **`S3_CrossFeature_PhaseBoundary_4x3`** | 12 | Feature universality across the analytical $C^2$ phase boundary $\gamma_{\mathrm{crit}}(\Delta m = 0.30) = 0.9345$ in bimodal `E2`. |
| **`S4_Gamma_And_Batch_Sweeps`** | 14 | 8-point bootstrapping discount sweep $\gamma \in [0.75, 0.995]$ + 6-point batch fan-compression sweep $B \in \{1, 2, 5, 10, 25, 50\}$ at constant sample budget $T = 1{,}000$. |
| **`S5_BehaviorMismatch_Mean_And_Sigma`** | 16 | 7-point policy mean gap $\Delta m \in [0.00, 0.90]$ + 9-point bidirectional $\sigma_\pi \in [0.55, 1.60]$ sweep crossing the narrow-behavior pole $\sigma_\pi = \sqrt{2}\sigma_\mu$. |
| **`S6_StepSize_And_Timescale_Imbalance`** | 12 | 7-point Actor/Critic step-size ratio $\eta_\pi / \eta_w \in [0.02, 3.33]$ + 5-point joint learning-rate ceiling sweep. |
| **`S7_LowDim_Scaling_And_RankCollapse`** | 14 | 7-point finite-width $\mathcal{O}(1/\sqrt{N})$ thermodynamic convergence ($N = 16 \to 10{,}000$) + 7-point underparameterized rank-collapse bottleneck ($N \le S = 128$). |

## Finished Configurations & GitHub Release Artifacts

The `V0001`--`V0132` release block spans 96 configurations on the 10-step Gaussian DMFT route and 36 emphatic-trace configurations on the 11-step Non-Gaussian Quenched DMFT (NGQ-DMFT) route across all `(J, TD, A, *, *, *)` (`V0001`--`V0066`) and `(J, TD, B, *, *, *)` (`V0067`--`V0132`) algorithms over `I`, `M`, and `T` sampling (`132/132` certified examples are committed in `examples/`).

- **Tracked directly in this Git repository (`examples/`)**: Complete microscopic equations (`.json`/`.tex`), step-by-step Wolfram symbolic derivations (`.wls`/`.json`/`.tex`), full Lean 4.15 and Coq 8.20 formal proof modules and kernel verification logs, compiled LaTeX/PDF derivation sheets, GPU compute implementations (`micro_mc_impl.py`, `macro_dmft_impl.py`), 104-condition quantitative metric tables (`.csv`), and the 104-condition atlas of every configuration (`*_all_conditions_atlas.png`).
- **Distributed via [GitHub Releases](https://github.com/LichanghengXJTU/Deadly-Triad-DMFT/releases)**: The compressed full-horizon macro/micro numerical curve archives (`*_macro_micro_averaged_curves.json.gz`, ~333 MB total across `V0001`--`V0132`) and the seven per-suite figures of every configuration (924 PNG figures), attached as tarballs with SHA-256 checksums. The figures can be regenerated from the curve archives with `python3 scripts/render_all_conditions_atlas.py --what suites`.

## Citation

Use the following citation for the project, its 1,584-configuration catalog, or its Lean and Coq formalizations.

```bibtex
@software{li2026deadlytriaddmft,
  author       = {Li, Enhui and Tang, Yazhe},
  title        = {{Deadly Triad - DMFT}: Completing 1584 Off-Policy Reinforcement Learning Configurations with Dynamical Mean-Field Theory, Formal Proofs, and GPU Validation},
  year         = {2026},
  version      = {3.3.0},
  license      = {MIT}
}
```

## License

Released under the [MIT License](LICENSE).
