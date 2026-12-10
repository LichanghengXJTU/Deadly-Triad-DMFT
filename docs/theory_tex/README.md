# Reference Analytical Formulations (`docs/theory_tex/`)

This folder provides modular LaTeX equation sheets corresponding to the two high-dimensional Dynamical Mean-Field Theory (DMFT) derivation routes and the analytical $C^2$ Non-Differentiability & Quenched Cramér Horizon Theorem.

## 1. 10-Step High-Dimensional Gaussian DMFT (`gaussian_10step/`)

Applies to non-emphatic Deadly Triad configurations (`dmft_route = GAUSSIAN_10_STEP`, e.g., `V0001`):

- `00_v0001_micro_six_eqs.tex` — Microscopic 6-equation Actor-Critic update system.
- `step01_fgf.tex` — Multi-sector MSRJD path generating functional $Z[J]$ and log-importance ratio identity.
- `step02_dirac_embedding.tex` — Multi-sector Dirac delta path-integral embedding.
- `step03_fourier_split.tex` — Fourier integral representation and random-feature current split.
- `step04_gauss_36terms.tex` — High-dimensional quenched Gaussian feature average and 36-term bilinear action $\mathcal{S}_{\mathrm{GA}}$.
- `step05_all_15_ops.tex` — 15 collective multi-sector DMFT order parameters $(H, U, Q)$ and quadratic $(k_c, k_a)$ scaling.
- `step06_macro_action_split.tex` — Conjugate Lagrange multipliers and 3-part macroscopic action $\mathcal{S}_{\mathrm{pair}} + \mathcal{S}_{\mathrm{AC}} + \sum_b \mathcal{S}_{\mathrm{traj},b}$.
- `step07_saddle_causality.tex` — Saddle-point stationarity, MSRJD causality ($Z[0]=1$), and $S$-dimensional Gram subspace projection.
- `step08_hst_full_matrices.tex` — Dual Hubbard-Stratonovich transformations and effective Langevin dynamics.
- `step09_tilted_wick_closure.tex` — Action-noise completion of squares, tilted Wick contractions, and dynamic second-moment threshold $v_{\mathrm{crit}} = (2\sigma_\mu^2 - \sigma_\pi^2)/2$.
- `step10_closed_evolution.tex` — Closed macroscopic mean evolution, Stein cross-covariance $R_n = P_n A_n^\top$, batch-$B$ noise covariance evolution, and Gram-Frobenius isometry.

## 2. 11-Step Non-Gaussian Quenched DMFT & $C^2$ Horizon Theorems (`nongaussian_11step_and_c2_theorems/`)

Applies to emphatic-trace configurations (`dmft_route = NGQ_11_STEP`, e.g., `V0020, V0025, V0030, V0032`–`V0036, V0040`) where multiplicative Kesten recursion $F_{t+1} = i(s'_t) + \gamma \rho_t F_t$ generates power-law heavy tails:

- `00_v0032_micro_eight_eqs.tex` & `step01_ng_*` .. `step11_ng_quenched_cramer_gram.tex` — Complete 11-stage Non-Gaussian Single-Site Functional Annealed/Quenched DMFT (`NGQ-DMFT`) derivation.
- `thm00_policy_cov_and_cgf_defs.tex` .. `thm07_c2_restoration_constraints_and_gamma_choice.tex` — Complete analytical statement and 4-part proof of the **Origin $C^2$ Non-Differentiability & Finite-Ensemble Quenched Cramér Horizon Theorem** ($T_{\max}(R) = \ln R / I(v_2)$), formally verified in Lean 4 (`formal_foundations/lean_c2_horizon_theorems/`).
