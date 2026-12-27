# Deadly Triad - DMFT

**Completing 1584 off-policy reinforcement learning configurations with high-dimensional dynamical mean-field theory (DMFT), Lean and Coq proofs, and GPU validation.**

**Results are available for 264 of 1,584 configurations (16.7%).** [`V0001`–`V0264`](#finished-configurations--github-release-artifacts) cover all four behavior policies for the `J` objective and `TD` critic. Each configuration includes the step-by-step LaTeX/PDF derivation, Wolfram symbolic checks, Lean 4.15 and Coq 8.20 proofs, and a GPU comparison of the macroscopic predictions with $R = 10{,}000$ microscopic trajectories across 104 conditions.

The catalog covers the *deadly triad* of off-policy learning, linear function approximation, and bootstrapping. For each actor-critic configuration, the workflow derives the macroscopic mean trajectory ($\bar{X}_n^{\mathrm{macro}}$) and noise covariance matrix ($P_n^{\mathrm{macro}}$), checks the derivation with Wolfram Language, Lean 4.15, and Coq 8.20, and compares the predictions with microscopic Monte Carlo trajectories. The baseline uses $N = 10{,}000$ dimensions and $R = 10{,}000$ trajectories. [Configuration catalog](data/linear_v_1584_configurations.tsv)

- **License** [MIT](LICENSE)
- **Python** 3.10 or later. [Package metadata](pyproject.toml)

## Results at a Glance

| | Value |
| --- | ---: |
| Published configurations | 264 (192 Gaussian DMFT, 72 Non-Gaussian Quenched DMFT) |
| Recorded conditions | 27,456 (264 configurations × 104 conditions) |
| Revised behavior D | 66 configurations, 6,864 conditions |
| D conditions with a paired update | 6,691 |
| D conditions with a shared return measurement | 6,691 |
| D median dynamics L2 error | 0.19% |
| D median covariance Frobenius error | 4.58% |
| D median discounted-return L2 error | 0.02% |

The [comparison tables](#accuracy-across-all-104-conditions) report the revised D runs and the original A, B and T runs separately. The [figure legend](#shaded-regions-quenched-horizon-and-gaussian-pole) explains the five window boundaries. Every condition stays in the record. An empty window has no estimate.

## Two Dynamical Mean-Field Theory Routes

Every configuration is a linear actor-critic system with parameters $X_n = (w_n, \theta_n^\pi, \dots)$ in $N = 10{,}000$ random features, updated from mini-batches of $B$ transitions with importance ratio $\rho = \pi/\mu$. As $N \to \infty$, the high-dimensional stochastic dynamics reduce to a closed set of macroscopic equations on an $S$-dimensional state space ($S = 128$). The workflow selects one of two derivation routes from the configuration tuple. [Theory sheets](docs/theory_tex/README.md)

### Route 1: 10-Step Closed Gaussian DMFT (`GAUSSIAN_10_STEP`, 192 configurations)

Used whenever no multiplicative emphatic trace is present. The derivation runs: (1) multi-sector MSRJD path generating functional $Z[J]$; (2) Dirac-delta embedding of the update rules; (3) Fourier representation and random-feature current split; (4) quenched Gaussian feature average (36-term bilinear action); (5) collective order parameters $(H, U, Q)$ with $k_c^2 : k_c k_a : k_a^2$ multiplier scaling; (6) conjugate multipliers and the three-part macroscopic action; (7) saddle point with causality $Z[0] = 1$; (8) dual Hubbard-Stratonovich decoupling into effective Langevin dynamics; (9) tilted Gaussian Wick contractions; (10) closed macroscopic evolution. For coupled tracking (behavior D), write the update in coefficient coordinates as $X_{n+1}=L X_n+G_n$. Here $L$ advances both old policy states together and $G_n=B^{-1}\sum_b g_{n,b}$ contains the sampled forces. The behavior component of $G_n$ is zero. The behavior parameter still moves.

```math
\bar X_{n+1}=L\bar X_n+\mathbb E G_n,\qquad
V_{n+1}=L V_n L^\top+L C_{XG}+C_{XG}^\top L^\top+C_{GG}.
```

Here $V_n=\mathrm{Cov}(X_n)$, $C_{XG}=\mathrm{Cov}(X_n,G_n)$ and $C_{GG}=B^{-2}\sum_{b,c}\mathrm{Cov}(g_{n,b},g_{n,c})$. The sampling law determines these moments. Each pair of edges in the same path can contribute. In the equivalent linearized drift notation, the Jacobian of the increment contains $L-I$, so the transition contains $L$ exactly once.

To compare physical covariance blocks we use $\lVert P_{ab,n}\rVert_F^2=\mathrm{tr}(K_a V_{ab,n} K_b V_{ab,n}^{\top})$. The policy means include the deterministic offsets. Nonlinear observables such as $\mathbb E\lVert X_n\rVert_2$ and $\mathbb E J(\pi_n)$ are integrated over the Gaussian field law.

The off-policy weight enters through $`\mathbb{E}[\rho^2 \mid \tau] = \frac{\sigma_\mu^2}{\sigma_\pi\sqrt{h}}\, e^{\tau^2/h}`$ with $h = 2\sigma_\mu^2 - \sigma_\pi^2$ and mean gap $\tau = m_\mu - m_\pi$. Its Gaussian average is finite only while the gap variance stays below the pole $v_{\mathrm{crit}} = h/2$. Frozen Gaussian behavior (`A`), tracking (`T`), and bidirectionally coupled tracking (`D`) can reach this pole at time $T_{\max}$, shown in pink in the figures. When $\sigma_\pi^2 \ge 2\sigma_\mu^2$ the pole is present from the first step ($T_{\max} = 0$). Behavior `B` mixes the target into the behavior policy, $\mu = (1 - \varepsilon)\pi + \varepsilon\mu_0$ with $\varepsilon = 0.25$, which bounds $\rho \le 1/(1-\varepsilon) = 4/3$ and removes this pole entirely.

### Route 2: 11-Step Non-Gaussian Quenched DMFT (`NGQ_11_STEP`, 72 configurations)

Used when the critic or actor multiplier is an emphatic follow-on trace, $F_{t+1} = i(s'_t) + \gamma\,\rho_t F_t$. This is a Kesten multiplicative recursion with moment function $M(p) = \gamma^p\, \mathbb{E}_\mu[\rho^p]$. The first moment is always contracting ($M(1) = \gamma < 1$), but the second moment can be expanding ($M(2) > 1$). In that case the trace has a power-law tail with index $\kappa \in (1, 2)$: its mean is finite, its variance is infinite, and its characteristic exponent behaves like $\Psi_\infty(k) = -c\,\lvert k \rvert^{\kappa}$ near the origin. It is $C^1$ but not $C^2$, so no Gaussian closure with a finite covariance exists.

The 11-step route therefore propagates the full single-site functional measure instead of two moments. Its stages are: (1) Markov/rollout path functional with the trace sector; (2) multi-constraint Dirac embedding including the Kesten recursion; (3) multi-step Fourier split; (4) trace-modulated quenched feature average; (5) trace-modulated collective order parameters; (6) weighted three-part macroscopic action; (7) causal MSRJD stationarity on the kernel span; (8) conditional Hubbard-Stratonovich transform and Non-Gaussian functional push-forward; (9) compact-support log-importance pole elimination; (10) Frechet mean and covariance evolution of the functional measure; (11) quenched quantile functional on $Q$ particles with quantile-tempered weights, Gram-Frobenius isometry, and the horizon

$$
T_{\max}(R) = \frac{\ln R}{I(v_2)}, \qquad I(v_2) = N_{\mathrm{act}}\!\left[\tfrac{1}{2}\ln\!\frac{2\sigma_\mu^2 - \sigma_\pi^2}{\sigma_\pi^2} - \frac{\sigma_\mu^2 - \sigma_\pi^2}{2\sigma_\mu^2 - \sigma_\pi^2}\right] + \frac{2\sigma_\mu^2\,\lVert m_\mu - m_\pi\rVert_2^2}{(2\sigma_\mu^2 - \sigma_\pi^2)^2}.
$$

The horizon is independent of the feature width $N$. For the benchmark $(\sigma_\mu, \sigma_\pi, \tau, \gamma, R) = (1.0, 0.8, 0.30, 0.995, 10^4)$ it equals 44 steps. This is the **Origin $C^2$ Non-Differentiability & Finite-Ensemble Quenched Cramér Horizon Theorem**, stated in [`docs/theory_tex/nongaussian_11step_and_c2_theorems/`](docs/theory_tex/nongaussian_11step_and_c2_theorems/) and proved in Lean 4 in [`formal_foundations/lean_c2_horizon_theorems/`](formal_foundations/lean_c2_horizon_theorems/).

## Shaded Regions: Quenched Horizon and Gaussian Pole

The revised D figures mark the earliest limit on a comparison. The figure can still show measurements outside that window. The underlying records preserve later events separately.

| Shading | Event | Last eligible comparison |
| --- | --- | --- |
| Gray | Quenched Cramér horizon for a supercritical trace | Last completed batch at or before the horizon |
| Pink | Gaussian policy-gap pole | Last completed batch before the crossing, or none at an initial pole |
| Amber | Micro or macro half-sample covariance discrepancy above 50% | Last completed batch before the split |
| Violet | Numerical failure | Last completed batch before failure |
| Blue-gray | Common data end | Last available shared batch |

The original A, B and T atlases retain their archived conventions. They have 1,440 gray and 1,405 pink conditions. Of the latter, 31 were marked only by an instantaneous trace-moment crossing. The revised D comparison records this diagnostic separately. The mixture bound belongs only to behavior B.

### Gray: the quenched Cramér horizon

Step 3 of the proof (the Cramér-Legendre rate $I(v_2)$) gives $R\,e^{-t\,I(v_2)} < 1 \iff t > T_{\max}(R)$. Past the horizon, fewer than one of the $R$ trajectories is expected to realize the large-deviation event that controls the second moment. The empirical covariance is then set by whichever rare trajectories happen to be sampled, so it is not self-averaging, and a second independent batch of 10,000 trajectories would produce a different curve. Step 4 of the proof turns this into a floor for *any* deterministic prediction $P$, compared against two independent ensembles $P^{(1)}, P^{(2)}$:

$$
\max_{j \in \{1,2\}} \frac{\lVert P - P^{(j)}\rVert_F}{\lVert P^{(j)}\rVert_F} \;\ge\; \frac{\lVert P^{(1)} - P^{(2)}\rVert_F}{\lVert P^{(1)}\rVert_F + \lVert P^{(2)}\rVert_F}.
$$

At the recorded checkpoints the microscopic half-sample diagnostic is $\tfrac12\lVert\widehat P_A-\widehat P_B\rVert_F/\lVert\widehat P\rVert_F$. It compares two samples. The prediction error instead compares macro and micro covariance at the same update. The dispersion of trajectories about their own mean is a third quantity.

### Pink: the Gaussian second-moment pole

For both tracking policies the test uses the variance of $m_\pi-m_\mu$,

```math
v_{\rm gap}(s)=\mathrm{Var}(m_\pi(s))+\mathrm{Var}(m_\mu(s))-2\,\mathrm{Cov}(m_\pi(s),m_\mu(s)).
```

The last panel of a condition shows the variance of the target policy field alone. A large value there can coexist with a small gap variance. A crossing of the Gaussian threshold is a statement about the second moment under that law. A finite simulation can continue to produce finite values beyond it.

For D with Markov sampling, each positive-mass component must satisfy the moment condition at the states reachable within the batch. If the solver merges rare phases before the next integral, it also checks the resulting Gaussian. Its covariance includes the between-phase difference of the means. Either test can be the first to detect a pole.

## Visual Overview

**[Download the V0199–V0264 offline gallery](https://github.com/LichanghengXJTU/Deadly-Triad-DMFT/releases/download/v3.4.0-V0199-V0264/V0199-V0264-pictures.zip)** (176 MiB). Extract the entire ZIP and open `index.html`. Use ← and → to switch configurations, ↑ and ↓ to change figures, and click to zoom. The gallery includes all 660 original PNGs and a SHA-256 manifest. [Open individual figures](examples/README.md) from the benchmark table.

Two types of figures cover the 104 conditions for each configuration. Every condition shows seven observables: critic norm $E[\lVert w_t\rVert_2]$, critic RMS $\sqrt{E[\lVert w_t\rVert_2^2]}$, actor norm $E[\lVert\theta_t^\pi\rVert_2]$, actor RMS $\sqrt{E[\lVert\theta_t^\pi\rVert_2^2]}$, target return $J(\pi_t)$, behavior return $J(\mu_t)$, and maximal policy variance $\max_s \mathrm{Var}[m_{\pi,t}(s)]$. Solid lines are the 10,000-trajectory microscopic Monte Carlo average and dashed lines are the macroscopic DMFT prediction. The [shading](#shaded-regions-quenched-horizon-and-gaussian-pole) identifies the comparison window. Each condition lists its dynamics L2, covariance Frobenius and target-return L2 errors for that window.

- **104-condition atlas (in this repository)**: `examples/<Vxxxx>_*/04_compute_and_curves/results/<Vxxxx>_all_conditions_atlas.png`, one compact panel per condition grouped by suite, with the seven observables overlaid after scaling each to its own range. All 264 atlases are linked from [`examples/README.md`](examples/README.md).
- **Seven per-suite figures per configuration** show each observable in physical units alongside an error summary. The [Behavior `T` release](https://github.com/LichanghengXJTU/Deadly-Triad-DMFT/releases/tag/v3.3.0-V0133-V0198) and the [Behavior `D` release](https://github.com/LichanghengXJTU/Deadly-Triad-DMFT/releases/tag/v3.4.0-V0199-V0264) each include 462 figures. Figures for earlier configurations can be generated from their curve archives.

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

The tables report medians over conditions with measurements. An update counts when both solvers report the same positive outer step in the comparison window. Returns use only the steps where both solvers evaluate the policy. A window that ends before the first update contributes no estimate. [Per-configuration and per-suite data](data/v0001_v0264_suite_summary.csv) · [Aggregation script](scripts/summarize_all_conditions.py)

### Revised D runs · V0199–V0264

The state comparison includes the active offsets. Both arms evaluate the 1,000-step discounted return from the uniform initial law with discount 0.995. The per-configuration reports list all 104 conditions, the endpoints of the comparison windows and the observation counts.

| Group | Grid cells | Cells with updates | Cells with returns | Dynamics L2 | Covariance Frobenius | Return L2 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| All | 6,864 | 6,691 | 6,691 | 0.19% | 4.58% | 0.02% |
| Gaussian DMFT | 4,992 | 4,891 | 4,891 | 0.17% | 4.49% | 0.03% |
| NGQ-DMFT | 1,872 | 1,800 | 1,800 | 0.25% | 4.87% | 0.01% |
| S1 | 1,056 | 1,056 | 1,056 | 0.22% | 2.73% | 0.04% |
| S2 | 1,320 | 1,320 | 1,320 | 0.29% | 4.12% | 0.03% |
| S3 | 792 | 792 | 792 | 0.21% | 2.62% | 0.04% |
| S4 | 924 | 924 | 924 | 0.14% | 5.63% | 0.01% |
| S5 | 1,056 | 883 | 883 | 0.14% | 5.31% | 0.00% |
| S6 | 792 | 792 | 792 | 0.20% | 5.37% | 0.01% |
| S7 | 924 | 924 | 924 | 0.29% | 3.07% | 0.02% |

### Archived A, B and T runs · V0001–V0198

These measurements retain the archived state and return definitions. The table excludes the first-batch proxies from windows shorter than one update. The original archives are unchanged.

| Group | Grid cells | Cells with updates | Cells with returns | Dynamics L2 | Covariance Frobenius | Return L2 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| All | 20,592 | 20,202 | 19,437 | 0.45% | 4.39% | 0.04% |
| Gaussian DMFT | 14,976 | 14,766 | 14,630 | 0.34% | 4.30% | 0.04% |
| NGQ-DMFT | 5,616 | 5,436 | 4,807 | 0.94% | 4.68% | 0.03% |
| S1 | 3,168 | 3,168 | 3,168 | 0.58% | 2.76% | 0.03% |
| S2 | 3,960 | 3,952 | 3,677 | 0.77% | 3.86% | 0.07% |
| S3 | 2,376 | 2,376 | 2,232 | 0.56% | 2.61% | 0.04% |
| S4 | 2,772 | 2,772 | 2,670 | 0.28% | 6.05% | 0.03% |
| S5 | 3,168 | 2,786 | 2,682 | 0.27% | 5.56% | 0.03% |
| S6 | 2,376 | 2,376 | 2,362 | 0.36% | 5.16% | 0.03% |
| S7 | 2,772 | 2,772 | 2,646 | 0.80% | 3.21% | 0.04% |

The Suite 1 medians of each individual configuration are tabulated in [`examples/README.md`](examples/README.md) and [`data/v0001_v0264_certified_benchmark.csv`](data/v0001_v0264_certified_benchmark.csv).

## Core Contributions & Architecture

1. **Taxonomy of 1,584 Deadly Triad Configurations ([`data/linear_v_1584_configurations.tsv`](data/linear_v_1584_configurations.tsv))**:
   Systematically enumerates every valid linear-$V$ 1-step off-policy Actor-Critic algorithm formed by:
   - **Objective (`2`)**: Episodic initial-value objective `J` vs. stationary behavior objective `B`.
   - **Critic Solver (`3`)**: Semi-gradient `TD`, `G2` (GTD2), and `TC` (TDC with fast auxiliary state $y$).
   - **Behavior Policy (`4`)**: Frozen Gaussian `A`, $\varepsilon$-mixture `B`, tracking `T`, and bidirectionally coupled proximal tracking `D`.
   - **Sampling \& State Multipliers (`66`)**: i.i.d. `I` (`16` multiplier pairs), continuing Markov `M` (`25` pairs), and trajectory rollout `T` (`25` pairs) over $(k_c, k_a) \in \{\texttt{unit}, \texttt{fixed}, \texttt{exact}, \texttt{trace}, \texttt{learned}\}^2$, yielding $2 \times 3 \times 4 \times 66 = 1{,}584$ distinct algorithms.

2. **Two DMFT Routes with a Proven Predictability Horizon ([`docs/theory_tex/`](docs/theory_tex/))**: The closed Gaussian route and the Non-Gaussian quenched route described [above](#two-dynamical-mean-field-theory-routes), together with the $C^2$ non-differentiability and quenched Cramér horizon theorem that locates $T_{\max}$.

### Reviewed workflow for new runs

The revised executor ties the review to the exact equations, proofs and code that will run.

```mermaid
flowchart TD
    S["Original catalog, entry point and CUDA operator"] --> M["Microscopic equations"]
    M --> D["Sequential Step01 through Step10 or Step11"]
    D --> W["Check each equality, route and Wolfram identity"]
    W --> L["Lean statements, proofs and MasterChain"]
    W --> C["Coq statements, proofs, MasterChain and coqchk"]
    L --> F["Check correspondence with the derivation"]
    C --> F
    F --> X["Microscopic simulator"]
    F --> Y["Macroscopic solver"]
    X --> T["Source alignment, independent update checks and FP64 tests"]
    Y --> T
    T --> D1["DeepSeek Flash checks the operator, derivation and proofs"]
    T --> D2["DeepSeek Flash checks both solvers and the runner"]
    D1 --> S1["Independent DeepSeek supervisor reconstructs the update across stages"]
    D2 --> S1
    S1 --> E{"Unresolved counterexample?"}
    E -->|Yes| H["Check the cited equality against the original operator"]
    H -->|Confirmed| H1["Correct the earliest defect and revalidate its dependents"]
    H1 -->|Equation or proof| W
    H1 -->|Implementation| T
    H -->|Refuted with evidence| E
    E -->|No| R{"Joint review already on file?"}
    R -->|No| O["One Astra review of all equations, proofs, code and grid"]
    O -->|Finding| H
    R -->|Revised inputs or prior findings| J["DeepSeek and individual review of the change and prior findings"]
    J -->|Unresolved| H
    O -->|Clear| K["Bind the complete evidence to the execution inputs"]
    J -->|Clear| K
    R -->|Identical approved inputs| K
    R -->|Pending response ID| I["Retrieve the submitted review by ID"]
    I -->|Finding| H
    I -->|Clear| K
    I -->|Unresolved| Z["Hold execution and preserve the submission record"]
    R -->|Interrupted before ID| Z
    K --> G["One worker per GPU, 104 conditions"]
    G --> A["Same-step comparison, window audit and failure diagnostics"]
    A --> P["Verify PDF formulas, seven suite plots and conclusions"]
    P --> U["Individual review of the configuration and complete results"]
    U -->|Verified error in the derivation, program or record| H
    U -->|Approved unchanged evidence| B["Eligible for replacement"]
```

DeepSeek Flash runs at maximum reasoning effort. Ten independent review areas cover the operator, the path law, collective fields, closure, proof chains, microscopic update, edge integrals, transport, observables and evaluation windows. Each collective-field and moment step has its own proof reviewer. A separate DeepSeek supervisor follows the same draw and old state through the entire calculation. Changing a formula invalidates the reviews whose inputs depend on it. The coordinator rereads the combined evidence.

GPT-6.3 Astra runs at maximum effort for one joint review. It receives the original classification, all equations, WLS, Lean and Coq files, both implementations, the runner, grid and independent checks together. It can flag a specific contradiction within the chosen Gaussian or NGQ closure. An objection to a premise, a preference for another notation or a large empirical error alone cannot change the theory. Neither reviewer edits the inputs.

A finding needs an exact source excerpt and a reproducible contradiction. An independent decision records the evidence for a correction or a refutation. After a correction the local checks and affected DeepSeek reviews run again. The workflow keeps the earlier Astra response and records who checked the revised inputs. It never presents a previous verdict as approval of new files. Each execution receipt binds the source hashes, review history and dispositions. The remote worker checks both solvers, runner and grid against that receipt. No model credentials enter the compute bundle.

Every condition retains its measured errors. Their magnitude has no role in approval, retries, or selection of the comparison window. The revised comparison uses the full parameter state, including the active offsets, and the uniformly initialized discounted return over 1,000 steps. Only common checkpoints inside the valid window contribute to the reported window errors. An empty window has no error estimate. Reports separate trajectory spread, half-sample instability, the Gaussian policy-gap pole and numerical failure. NGQ uses the critic Gram norm in its weights and propagates the original particles. Its quadrature count is independent of the microscopic trajectory count.

The supervisor submits each review in background mode with `store=false`. The provider temporarily holds the result for retrieval. Once the response ID has been saved, the same input can resume by polling that ID without generating a second answer. An interrupted submission with no ID is left unresolved. A partial result can never authorize execution.

Each run saves API usage in `00_audit/model_usage.jsonl`. Run `python3 scripts/model_costs.py examples --output /tmp/dmft-costs` to generate per-configuration Markdown and CSV tables. Only examples with usage ledgers appear. V0001–V0198 have no ledger. For a new run replace `examples` with `"$run_dir"`. Dollar estimates use returned token counts at list prices. The tables separate earlier and one-pass submission counts and flag missing usage. Server rental is separate. Console logs and service response IDs stay private. In the revised examples, `00_audit/manual_review.json` includes the review history under `public_submissions` and the file hashes used for verification.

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
│   ├── v0001_v0264_certified_benchmark.csv # Per-configuration certification and Suite 1 metrics
│   └── v0001_v0264_suite_summary.csv      # Per-configuration x per-suite medians over all 104 conditions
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
│   ├── README.md                          # Per-configuration table with links to all 264 atlases
│   └── V0001_Gaussian_DMFT/ .. V0264_Gaussian_DMFT/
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
- **WolframScript** is optional. The [built-in symbolic checker](src/validators/wolfram_validator.py) runs first. When enabled and available, `wolframscript` must also pass.

Compile the shared Coq 8.20 and Lean 4.15 foundational libraries once:

```bash
bash scripts/build_formal_foundations.sh
```

### 3. API & Optional Remote GPU Configuration

Set the read-only classification source directory and worker credentials. Full runs also need the reviewer credential and a GPU node. The private YAML override `configs/workflow_config.local.yaml` accepts `llm_api.api_key` and `supervisor.api_key`. Keep this file private with mode 600. The OpenAI environment variable takes precedence over the private reviewer key.

```bash
export DMFT_CLASSIFICATION_SRC="/path/to/classification/src"
export OPENAI_API_KEY="<SUPERVISOR APIKEY>"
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

# Emphatic trace, local derivation, proofs, both solvers and PDF. Skip joint review and GPU.
./bin/dmft-derive V0032 --output-dir "$run_dir/V0032" --skip-remote-gpu

# Resume V0032 with GPU validation using the checkpoints from the previous command.
./bin/dmft-derive V0032 --output-dir "$run_dir/V0032" --from-stage 4 --reuse-certified-stage4-code
```

### 2. Multi-Server / Multi-GPU Continuous Cluster Execution

Configure the private GPU pool using [the example registry](configs/gpu_pool_servers.example.json). The probe can install missing dependencies on the GPU nodes. Keep one staging directory across repairs. Create the derivation drafts before starting the batch controller. It dispatches only completed drafts that are ready for review.

```bash
./bin/dmft-pool --probe-only
run_dir="$(mktemp -d)"
for i in $(seq 199 264)
do
    cid=$(printf 'V%04d' "$i")
    ./bin/dmft-derive "$cid" --derive-only --output-dir "$run_dir/$cid" || break
done
python3 scripts/review_batch.py "$run_dir" --start 199 --end 264
```

Check `progress_costs.csv` for any missing or incomplete drafts. Resume unfinished drafts in the same directory. Once the drafts are ready, start the formal checks and GPU runs.

```bash
python3 scripts/review_batch.py "$run_dir" --start 199 --end 264 --dispatch --watch
```

Run the batch script without `--dispatch` for reporting alone. The controller never publishes. A rejected review leaves its evidence in the audit directory. Correct the affected step, resume from it, and verify the regenerated results before recording the individual review.

If a batch stops at `inspect_failure`, check the last submission in `00_audit`. If a review is still pending with a response ID and unchanged inputs, resume in the private working directory with the OpenAI credential to retrieve it. A public checkout lacks the retrieval ID. Polling cannot restart a failed request. For example, use the following command for V0199.

```bash
./bin/dmft-derive V0199 --output-dir "$run_dir/V0199" --from-stage 4 --reuse-certified-stage4-code
```

The workflow checks the source hashes before it polls. A submission without a response ID remains unresolved. Preserve the audit directory throughout the run. Starting in a new directory would lose the submission history. Once the review is complete, DeepSeek can check repairs and the controller can replay approvals without the OpenAI credential.

### 3. Run Offline Repository & Validator Integrity Tests

The current static checks pass for all 66 revised examples, V0199–V0264. The size of a measured prediction error has no effect on the verdict.

```bash
python3 -m unittest discover -s tests -v
python3 scripts/audit_static_examples.py --out-json /tmp/dmft-static.json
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

[`V0001`–`V0264`](examples/README.md) include 192 configurations on the 10-step Gaussian DMFT route and 72 on the 11-step Non-Gaussian Quenched DMFT route. Each of the four behavior policies covers all 66 combinations of sampling protocol and multiplier pair. Frozen Gaussian behavior (`A`) covers `V0001`–`V0066`, the bounded mixture (`B`) covers `V0067`–`V0132`, tracking (`T`) covers `V0133`–`V0198`, and bidirectionally coupled tracking (`D`) covers `V0199`–`V0264`.

**Behavior D revision.** All 66 configurations were rerun. They use the tracking Gaussian likelihood ratio, with the synchronous coupling in the old-state map. Step 11 weights observations by the critic Gram norm and trace, and passes the original particles to the next batch. See the [V0255 ratio proof](examples/V0255_NonGaussian_NGQ_DMFT/03_formal_verification/coq/Step09.v) and its [condition table](examples/V0255_NonGaussian_NGQ_DMFT/04_compute_and_curves/results/V0255_comparison.md). The [original D archive](https://github.com/LichanghengXJTU/Deadly-Triad-DMFT/releases/tag/v3.3.0-V0199-V0264) remains available for historical comparisons.

- **Tracked directly in this Git repository (`examples/`)**: Complete microscopic equations (`.json`/`.tex`), step-by-step Wolfram symbolic derivations (`.wls`/`.json`/`.tex`), full Lean 4.15 and Coq 8.20 formal proof modules and kernel verification logs, compiled LaTeX/PDF derivation sheets, GPU compute implementations (`micro_mc_impl.py`, `macro_dmft_impl.py`), 104-condition quantitative metric tables (`.csv`), and the 104-condition atlas of every configuration (`*_all_conditions_atlas.png`).
- **GitHub Releases** provide the full-horizon macro/micro curves (`*_macro_micro_averaged_curves.json.gz`) with SHA-256 checksums. Download the curve archives for [`V0001`–`V0132`](https://github.com/LichanghengXJTU/Deadly-Triad-DMFT/releases/tag/v3.3.0-V0001-V0132), [`V0133`–`V0198`](https://github.com/LichanghengXJTU/Deadly-Triad-DMFT/releases/tag/v3.3.0-V0133-V0198) and [`V0199`–`V0264`](https://github.com/LichanghengXJTU/Deadly-Triad-DMFT/releases/tag/v3.4.0-V0199-V0264). Verify each checksum against its own release and extract the archives at the repository root.

To build the offline gallery locally, extract the behavior D suite figures at the repository root and run `python3 scripts/package_result_pictures.py --output /tmp/dmft-gallery`. The script checks every PNG against its original review digest before packaging.

Run `python3 scripts/export_certified_benchmark_summary.py` from a Git checkout to rebuild the benchmark CSV and example index. With all 264 matching curve files in place, run `python3 scripts/summarize_all_conditions.py` to rebuild the suite table. To redraw all 1,848 figures, use `python3 scripts/render_all_conditions_atlas.py --what suites` in a separate copy. Rendering overwrites existing figures and can change their file hashes.

## Citation

Use the following citation for the project, its 1,584-configuration catalog, or its Lean and Coq formalizations.

```bibtex
@software{li2026deadlytriaddmft,
  author       = {Li, Enhui and Tang, Yazhe},
  title        = {{Deadly Triad - DMFT}: Completing 1584 Off-Policy Reinforcement Learning Configurations with Dynamical Mean-Field Theory, Formal Proofs, and GPU Validation},
  year         = {2026},
  version      = {3.4.0},
  license      = {MIT}
}
```

## License

Released under the [MIT License](LICENSE).
