# Deadly Triad - DMFT Data & Configuration Taxonomy

This directory holds the canonical operator taxonomy of **1,584 linear-value off-policy reinforcement learning configurations** (`V0001`–`V1584`) under Sutton's **Deadly Triad** (off-policy learning, linear function approximation, and bootstrapping), together with empirical benchmark results for the first 40 finished configurations.

## Files

| File | Description |
| --- | --- |
| `linear_v_1584_configurations.tsv` | Complete 22-column specification for all 1,584 RL configurations (`V0001`–`V1584`), detailing objective, Critic/Actor state multipliers, Critic solver, sampling protocol, behavior policy mechanism, active parameter blocks, microscopic operator forces ($H_w, H_\theta, H_y, H_\eta, H_\beta$), followon trace recursion, and update clock. |
| `v0001_v0040_certified_benchmark.csv` | Consolidated benchmark metrics across the first 40 end-to-end certified configurations (`V0001`–`V0040`: 31 Gaussian 10-step configurations and 9 Non-Gaussian NGQ 11-step emphatic-trace configurations), evaluated across 104 orthogonal conditions (baseline $N = 10{,}000$ features and $R = 10{,}000$ Monte Carlo trajectories). |

## Combinatorial Structure of the 1,584 Configurations

Every configuration `Vxxxx` is uniquely indexed by a six-axis operator tuple `(objective, critic_solver, behavior_policy, sampling, critic_multiplier, actor_multiplier)`:

$$2\ (\text{Objectives}) \times 3\ (\text{Critic Solvers}) \times 4\ (\text{Behavior Policies}) \times \bigl(16\ (\text{i.i.d. Multiplier Pairs}) + 25\ (\text{Markov Pairs}) + 25\ (\text{Rollout Pairs})\bigr) = 24 \times 66 = 1,584.$$

1. **Objective (`J` vs. `B`)**:
   - `J`: Episodic start distribution $p_0(s) = 1/S$ with interest source $i(s') = (1 - \gamma) p_0(s') / q(s')$.
   - `B`: Stationary behavior start $q(s) = d_\mu(s)$ with uniform interest $i(s') = 1 - \gamma$.
2. **Critic Solver (`TD`, `G2`, `TC`)**:
   - `TD`: Semi-gradient 1-step TD ($\Delta_t \phi(s_t)$).
   - `G2` (GTD2) & `TC` (TDC): Gradient-TD two-timescale solvers introducing auxiliary fast-timescale vector $y \in \mathbb{R}^N$.
3. **Behavior Policy (`A`, `B`, `T`, `D`)**:
   - `A`: Frozen external Gaussian behavior policy $\mu(a|s) = \mathcal{N}(b_\mu, \sigma_\mu^2)$.
   - `B`: $\varepsilon$-mixture behavior policy $\mu = (1 - \varepsilon)\pi_\theta + \varepsilon \nu$ ($\rho \le 1/(1-\varepsilon)$ uniformly bounded).
   - `T`: Parametric tracking behavior $\mu_\beta$ ($\beta_{n+1} = \beta_n + \kappa(\theta_n - \beta_n)$).
   - `D`: Bidirectionally coupled tracking behavior $\mu_\beta$ with proximal Actor pull $\lambda(\beta_n - \theta_n)$.
4. **Sampling (`I`, `M`, `T`) & State Multipliers (`kc, ka`)**:
   - `I`: i.i.d. transitions $s_t \sim q_\mu$ (`trace` excluded $\implies 4 \times 4 = 16$ pairs).
   - `M`: Continuing Markov chain $s_{t+1} = s'_t$ ($5 \times 5 = 25$ pairs).
   - `T`: Frozen-round ordered trajectory segments ($5 \times 5 = 25$ pairs).
   - Multipliers $\in \{\texttt{unit}, \texttt{fixed}, \texttt{exact}, \texttt{trace}, \texttt{learned}\}$ route automatically to either **10-Step Closed Gaussian DMFT** (when `trace` is absent) or **11-Step Non-Gaussian Quenched Functional DMFT (`NGQ-DMFT`)** (when `trace` is active in $k_c$ or $k_a$).
