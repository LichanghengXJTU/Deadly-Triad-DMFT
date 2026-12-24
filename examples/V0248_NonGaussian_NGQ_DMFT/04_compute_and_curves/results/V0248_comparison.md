# V0248 macro and micro comparison

NGQ-DMFT uses Q = 25600 particles. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2. Each microscopic replica uses one rollout of B transitions per update (CUDA paths = 1, horizon = B). The R replicas evolve independently. Their average estimates the observables after the update. Each rollout starts from a fresh uniform state. Trace norm averages the within-rollout RMS of incoming traces. The terminal trace is recorded separately and enters the particle weights. Dynamic M2 uses the first action of the next batch. Crossing one describes a single multiplier. A product over dependent steps requires its joint law.

Of 104 conditions, 100 have a paired checkpoint and 4 have none. The count with exactly one checkpoint is 38. Numerical failures affected 0 conditions.

## How to read the errors

- All percentages use the microscopic reference. Updates pair at the same positive outer step n and transition t = nB. The theoretical horizon includes equality. A pole, half-split discrepancy above 50%, or numerical failure excludes the event batch.
- Dynamics and covariance errors average the relative L2 and Frobenius errors over eligible checkpoints. The parameter mean includes the fixed coordinate offsets. The charge comparison omits those offsets. Unmatched bases use state fields, identified in the space column.
- The atlas shows actor-only variance. CL07 and CL09 plot the maximum over states of the variance of the target minus behavior mean, including their cross-covariance. The Gaussian pole test uses the corresponding conditional gap variance. The NGQ Gaussian reference crossing is diagnostic only.
- In CL06 and CL15, gamma near 0.9345 solves gamma² E[rho²] = 1 for the initial trace law. The CSV records this moment at initialization as M2_mellin. Dynamic trace moments and Kesten roots apply only to trace updates. The moment pole has its own column.
- CL16 compares matched Gram matrices at N = 16 and 128. The S1 width of 10000 uses different discount, initial gap and target width, so it stays in S1.
- Target and behavior returns use a uniform initial state, 1000 rewards, discount 0.995 and no normalization. Their L2 errors use only the shared evaluation times in the window.
- Spread is the maximum microscopic RMS distance from the mean divided by the norm of that mean over eligible checkpoints. It measures variation among trajectories. Noise measures the discrepancy between the two covariance matrices.
- A missing positive update or a zero reference norm gives n/a. The checkpoint count excludes initialization. A single checkpoint cannot establish long-run agreement.

## Suite medians in percent

Parentheses give the number of measured conditions for each median.

| Suite | Total | Dynamics | Charge | Noise | Target return | Behavior return |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| All conditions | 104 | 0.3024 (100) | 0.7006 (100) | 4.7525 (100) | 0.00215 (100) | 0.0014 (100) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.30155 (16) | 0.6545 (16) | 2.5061 (16) | 0.00925 (16) | 0.00725 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.34025 (20) | 0.95495 (20) | 4.2987 (20) | 0.0008 (20) | 0.00075 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.25565 (12) | 1.1995 (12) | 2.3134 (12) | 0.00165 (12) | 0 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.26885 (14) | 0.7266 (14) | 5.6675 (14) | 0.0008 (14) | 0.00015 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.2771 (12) | 0.64715 (12) | 6.5152 (12) | 0.00095 (12) | 0.0003 (12) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.2367 (12) | 0.3671 (12) | 6.4173 (12) | 0.0026 (12) | 0.0018 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.52145 (14) | 1.4017 (14) | 3.6295 (14) | 0.0038 (14) | 0.0026 (14) |

## Paired measurements by condition

[Atlas](V0248_all_conditions_atlas.png) · [All observables and event times](V0248_grid_all_conditions_metrics.csv) · [Contrast panels](V0248_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.214 | 0.3123 | 7.3437 | 0.0064 | 0.0053 | 43.941 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2388 | 0.3541 | 7.4093 | 0.0018 | 0.0012 | 44.107 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1804 | 0.2645 | 4.2576 | 0.0023 | 0.0015 | 43.666 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1594 | 0.2534 | 2.7052 | 0.0078 | 0.0058 | 41.85 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2755 | 0.5396 | 2.0622 | 0.0094 | 0.0067 | 42.118 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3526 | 0.7021 | 2.6604 | 0.0031 | 0.002 | 41.616 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3006 | 0.4101 | 2.4238 | 0.0063 | 0.0061 | 51.539 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2533 | 0.5588 | 3.4232 | 0.0091 | 0.0078 | 48.267 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.394 | 0.9024 | 2.3547 | 0.0264 | 0.025 | 62.012 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3313 | 0.6542 | 2.2375 | 0.028 | 0.0265 | 62.086 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3025 | 0.6548 | 1.4342 | 0.0208 | 0.0173 | 59.012 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5454 | 0.6955 | 1.8961 | 0.039 | 0.032 | 54.402 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4225 | 0.6997 | 1.9749 | 0.0187 | 0.0147 | 61.526 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2794 | 0.785 | 2.5884 | 0.0307 | 0.0251 | 61.748 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3815 | 1.2042 | 1.8006 | 0.0081 | 0.0035 | 58.795 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3405 | 1.1743 | 2.8257 | 0.04 | 0.0308 | 55.251 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2402 | 0.254 | 6.8172 | 0.0039 | 0.0033 | 77.707 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4052 | 0.4743 | 2.2343 | 0.0032 | 0.0025 | 114.64 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.466 | 0.7015 | 2.8029 | 0.0048 | 0.0042 | 128.4 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4946 | 0.6992 | 1.9993 | 0.0227 | 0.0206 | 91.814 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3023 | 0.3318 | 6.0105 | 0.0006 | 0.0005 | 74.412 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3381 | 0.416 | 2.3315 | 0.0006 | 0.0006 | 102.2 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.5817 | 1.0025 | 2.1268 | 0.0018 | 0.0014 | 105.28 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3161 | 0.5556 | 1.5607 | 0.001 | 0.0009 | 74.015 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1709 | 0.2793 | 7.376 | 0.0022 | 0.0014 | 32.61 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.307 | 0.6329 | 2.0038 | 0.0189 | 0.015 | 31.821 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5181 | 1.0522 | 2.5323 | 0.0528 | 0.0496 | 62.856 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5985 | 1.4983 | 2.5333 | 0.0465 | 0.0442 | 61.863 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3424 | 0.9074 | 5.4847 | 0 | 0 | 32.179 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.4195 | 2.3103 | 3.1126 | 0 | 0 | 28.447 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.8934 | 12.242 | 12.506 | 0.0002 | 0 | 22.97 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3233 | 6.406 | 5.5659 | 0.0003 | 0 | 15.642 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.4786 | 1.7026 | 5.5076 | 0 | 0 | 45.347 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.2925 | 2.2203 | 6.0814 | 0.0001 | 0 | 31.845 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.192 | 3.3207 | 5.761 | 0.0004 | 0 | 26.2 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.2753 | 6.8976 | 9.4012 | 0.0001 | 0 | 17.918 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2426 | 0.4744 | 2.6406 | 0.003 | 0.0015 | 31.526 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2614 | 0.6716 | 2.8894 | 0.0061 | 0.0057 | 31.489 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4062 | 0.6296 | 2.2114 | 0.0086 | 0.0062 | 36.526 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2268 | 0.4493 | 1.0026 | 0.0193 | 0.0177 | 33.77 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2088 | 1.1244 | 2.8028 | 0.0017 | 0 | 29.061 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.197 | 1.0714 | 1.8728 | 0.0005 | 0 | 28.759 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3049 | 1.5727 | 2.4154 | 0.0016 | 0 | 35.29 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2499 | 1.2892 | 1.7397 | 0.0024 | 0 | 33.625 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2346 | 1.2745 | 2.6086 | 0.0002 | 0 | 28.675 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3829 | 2.0506 | 2.0808 | 0.0001 | 0 | 28.769 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3979 | 2.0601 | 2.6052 | 0 | 0 | 35.317 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2686 | 1.4275 | 1.1528 | 0.0001 | 0 | 33.122 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2129 | 0.354 | 9.0773 | 0.0023 | 0.0014 | 33.473 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1775 | 0.292 | 8.1125 | 0.0033 | 0.0024 | 32.99 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2156 | 0.392 | 7.3965 | 0.0017 | 0.0009 | 32.694 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1669 | 0.2727 | 7.1853 | 0.0074 | 0.0057 | 32.648 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1682 | 0.2873 | 6.7748 | 0.0052 | 0.0036 | 32.35 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3795 | 1.0062 | 5.2189 | 0.001 | 0 | 32.309 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3455 | 0.9187 | 5.1003 | 0.0003 | 0 | 32.154 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2959 | 0.7843 | 5.7198 | 0.0001 | 0 | 32.079 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.6922 | 1.9406 | 5.6151 | 0.0002 | 0.0001 | 51.736 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.4537 | 1.2788 | 5.1197 | 0.0006 | 0.0003 | 44.76 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 55 | 1 | 2 | theoretical horizon | 0.4036 | 1.1278 | 4.8733 | 0.0002 | 0.0001 | 37.111 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.4176 | 1.1566 | 5.579 | 0.0003 | 0.0002 | 30.882 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.2418 | 0.6689 | 5.5674 | 0.0004 | 0 | 22.017 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 50 | 1 | 1 | theoretical horizon | 0.206 | 0.5689 | 7.2376 | 0.0017 | 0 | 16.828 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.2784 | 0.2784 | 6.5357 | 0.0009 | 0.0007 | 86.162 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.2455 | 0.2871 | 6.6862 | 0.0036 | 0.0029 | 65.032 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2117 | 0.3124 | 6.7992 | 0.0021 | 0.0016 | 43.417 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 40 | 1 | 1 | theoretical horizon | 0.2758 | 0.8498 | 6.7875 | 0.0013 | 0 | 27.843 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 20 | 1 | 1 | theoretical horizon | 0.3769 | 1.5981 | 5.3527 | 0.0005 | 0 | 20.28 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 10 | 1 | 1 | theoretical horizon | 0.2662 | 1.5584 | 6.8646 | 0.0004 | 0 | 15.303 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.548 | 0.9515 | 5.5992 | 0.0001 | 0 | 52.247 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 30 | 1 | 1 | theoretical horizon | 0.5313 | 0.9533 | 6.2685 | 0.001 | 0 | 48.567 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.191 | 0.274 | 6.4946 | 0.0029 | 0.0021 | 45.808 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2073 | 0.3006 | 6.8909 | 0.0017 | 0.0016 | 43.271 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2855 | 0.4445 | 6.2797 | 0.0007 | 0.0006 | 41.508 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.4438 | 0.9398 | 4.8072 | 0.0001 | 0 | 39.77 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2281 | 0.3494 | 7.1267 | 0.0001 | 0.0001 | 43.242 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1858 | 0.2759 | 7.3805 | 0.0007 | 0.0006 | 43.461 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.24 | 0.3234 | 6.9083 | 0.001 | 0.0006 | 43.34 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2074 | 0.31 | 6.7601 | 0.0025 | 0.0017 | 43.653 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2567 | 0.3848 | 6.3364 | 0.0042 | 0.0028 | 43.879 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2334 | 0.3493 | 6.4981 | 0.0045 | 0.0027 | 45.9 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2129 | 0.3094 | 6.9447 | 0.0108 | 0.0084 | 50.198 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2077 | 0.421 | 2.1412 | 0.0004 | 0.0003 | 30.821 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3896 | 0.5998 | 1.9759 | 0.0009 | 0.0009 | 31.059 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4061 | 0.5928 | 1.9558 | 0.0027 | 0.0019 | 44.367 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.311 | 0.4171 | 3.1949 | 0.0048 | 0.0033 | 79.056 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6108 | 0.7762 | 2.8598 | 0.0312 | 0.0255 | 111.61 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5604 | 1.7572 | 20.977 | 0.0083 | 0.0057 | 44.498 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.4094 | 1.576 | 9.8812 | 0.0216 | 0.0168 | 43.597 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9302 | 1.0493 | 6.4962 | 0.0123 | 0.0096 | 44.313 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7425 | 0.8283 | 4.6979 | 0.0122 | 0.0095 | 43.734 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3601 | 0.4072 | 2.8627 | 0.002 | 0.0013 | 43.952 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2022 | 0.2407 | 2.1234 | 0.0027 | 0.002 | 43.931 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1197 | 0.1459 | 2.1033 | 0.0128 | 0.01 | 44.07 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1899 | 0.875 | 1.6515 | 0.0005 | 0.0004 | 33.603 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.71 | 3.1768 | 4.8842 | 0.0007 | 0.0009 | 34.608 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.6508 | 2.8977 | 3.3738 | 0.0024 | 0.0012 | 34.469 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.2736 | 1.2273 | 2.5383 | 0.001 | 0.0009 | 34.653 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.5116 | 2.3787 | 3.0757 | 0.0005 | 0.0005 | 33.991 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.5313 | 4.548 | 5.6262 | 0.0049 | 0.0037 | 33.866 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.4615 | 3.8881 | 3.8852 | 0.0094 | 0.0032 | 34.654 |
