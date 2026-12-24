# V0249 macro and micro comparison

Gaussian DMFT integrates observables over the predicted field law. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2. Each microscopic replica uses one rollout of B transitions per update (CUDA paths = 1, horizon = B). The R replicas evolve independently. Their average estimates the observables after the update.

Of 104 conditions, 102 have a paired checkpoint and 2 have none. The count with exactly one checkpoint is 2. Numerical failures affected 0 conditions.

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
| All conditions | 104 | 0.14615 (102) | 0.40945 (102) | 3.7256 (102) | 0.0167 (102) | 0.01145 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.15145 (16) | 0.564 (16) | 2.4436 (16) | 0.02125 (16) | 0.0171 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.19115 (20) | 0.68195 (20) | 2.7742 (20) | 0.03405 (20) | 0.02135 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.1994 (12) | 0.4776 (12) | 2.1585 (12) | 0.04365 (12) | 0.03065 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.1065 (14) | 0.27985 (14) | 5.8919 (14) | 0.00385 (14) | 0.00275 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.1124 (14) | 0.27565 (14) | 5.2503 (14) | 0.0032 (14) | 0.00325 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.14395 (12) | 0.38215 (12) | 5.4171 (12) | 0.0083 (12) | 0.0062 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.17845 (14) | 0.6626 (14) | 2.427 (14) | 0.02855 (14) | 0.018 (14) |

## Paired measurements by condition

[Atlas](V0249_all_conditions_atlas.png) · [All observables and event times](V0249_grid_all_conditions_metrics.csv) · [Contrast panels](V0249_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1113 | 0.2652 | 6.061 | 0.0052 | 0.0043 | 16.194 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1253 | 0.347 | 6.372 | 0.0056 | 0.0039 | 16.232 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0995 | 0.2623 | 3.7888 | 0.0042 | 0.0024 | 15.307 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0616 | 0.1847 | 2.4583 | 0.0089 | 0.005 | 12.211 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1242 | 0.4081 | 2.2848 | 0.0216 | 0.017 | 23.475 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2076 | 0.557 | 2.1999 | 0.0128 | 0.0101 | 23.589 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1314 | 0.3805 | 2.5808 | 0.0165 | 0.0118 | 27.207 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1291 | 0.3979 | 2.3055 | 0.0209 | 0.0111 | 24.737 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.232 | 1.0035 | 2.5899 | 0.0784 | 0.0684 | 29.282 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1651 | 0.5771 | 1.9917 | 0.04 | 0.033 | 29.189 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.213 | 0.571 | 1.4919 | 0.0446 | 0.0397 | 30.51 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3704 | 0.8366 | 2.4721 | 0.1232 | 0.0956 | 26.481 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1798 | 0.7453 | 2.3847 | 0.0371 | 0.0225 | 25.863 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1759 | 0.7796 | 2.429 | 0.0167 | 0.0176 | 25.856 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1586 | 1.2842 | 2.2139 | 0.0509 | 0.0335 | 26.065 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1443 | 1.277 | 3.6624 | 0.0455 | 0.0172 | 23.696 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0959 | 0.2303 | 5.2636 | 0.0074 | 0.0063 | 16.109 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1746 | 0.3537 | 1.9294 | 0.0129 | 0.0085 | 24.259 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.154 | 0.5317 | 1.9832 | 0.0234 | 0.0198 | 30.347 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1904 | 0.6167 | 1.9352 | 0.0814 | 0.0708 | 25.897 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0921 | 0.2457 | 4.8004 | 0.0079 | 0.0065 | 15.795 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1528 | 0.4886 | 1.9517 | 0.0401 | 0.0336 | 22.445 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.136 | 0.841 | 2.017 | 0.046 | 0.0352 | 28.145 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2246 | 0.7472 | 2.525 | 0.0176 | 0.012 | 23.895 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1016 | 0.2594 | 6.3067 | 0.0027 | 0.0015 | 16.499 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2003 | 0.5512 | 2.0556 | 0.0352 | 0.0149 | 23.815 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2222 | 0.9823 | 2.8619 | 0.038 | 0.0239 | 29.634 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.302 | 1.3916 | 2.5338 | 0.0511 | 0.0435 | 26.468 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1076 | 0.269 | 4.6897 | 0.0067 | 0.0046 | 17.071 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1331 | 0.5406 | 2.6865 | 0.0329 | 0.0121 | 25.784 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3406 | 2.3336 | 3.9061 | 0.0245 | 0.0229 | 31.988 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1919 | 1.7144 | 2.5572 | 0.0234 | 0.0178 | 28.093 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 144 | 1 | 3 | micro half split | 0.2365 | 1.97 | 4.812 | 0.2515 | 0.1346 | 23.471 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.4769 | 1.0198 | 17.279 | 5.3464 | 5.0394 | 22.01 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 404 | 2 | 9 | micro half split | 0.3435 | 2.2149 | 5.1194 | 3.4312 | 2.8851 | 39.353 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 437 | 2 | 9 | micro half split | 0.3719 | 3.1922 | 7.5518 | 3.5167 | 2.9161 | 47.97 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2025 | 0.5004 | 2.2297 | 0.027 | 0.0124 | 24.101 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1246 | 0.3843 | 2.4061 | 0.0447 | 0.0258 | 24.038 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2636 | 0.5258 | 2.1545 | 0.0224 | 0.0066 | 28.191 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1555 | 0.4461 | 1.6647 | 0.05 | 0.0492 | 25.658 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2095 | 0.4548 | 2.5218 | 0.0438 | 0.0295 | 24.608 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1788 | 0.3813 | 2.5808 | 0.0411 | 0.0267 | 24.396 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2071 | 0.5123 | 1.7942 | 0.0435 | 0.0318 | 28.448 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1999 | 0.7971 | 2.2738 | 0.0518 | 0.0369 | 25.948 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.148 | 0.3713 | 1.9529 | 0.0502 | 0.0442 | 25.426 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1989 | 0.5509 | 2.1626 | 0.0222 | 0.0132 | 25.596 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2052 | 0.5512 | 1.6136 | 0.0366 | 0.0441 | 29.89 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1084 | 0.1968 | 1.3674 | 0.1113 | 0.0813 | 28.283 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1165 | 0.2884 | 7.8552 | 0.0024 | 0.0014 | 16.032 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.116 | 0.2858 | 7.0784 | 0.0024 | 0.0014 | 16.335 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1111 | 0.3102 | 6.3097 | 0.0022 | 0.0012 | 16.521 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1131 | 0.2556 | 6.1412 | 0.009 | 0.007 | 16.592 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1023 | 0.2853 | 5.6426 | 0.0063 | 0.0043 | 16.655 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1066 | 0.271 | 5.5987 | 0.0107 | 0.0082 | 16.767 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1143 | 0.2601 | 4.9336 | 0.0073 | 0.0057 | 16.913 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1182 | 0.2667 | 4.5177 | 0.0094 | 0.0071 | 17.031 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1064 | 0.4138 | 10.17 | 0.0167 | 0.0129 | 14.122 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.0929 | 0.3471 | 8.2536 | 0.0048 | 0.0037 | 12.268 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.0991 | 0.3198 | 6.5637 | 0.0029 | 0.0018 | 15.005 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1052 | 0.2744 | 4.8566 | 0.0025 | 0.0016 | 16.131 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1001 | 0.2323 | 4.4146 | 0.0023 | 0.0015 | 12.89 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0663 | 0.1899 | 4.1079 | 0.0016 | 0.0006 | 9.4172 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.106 | 0.2506 | 5.1627 | 0.0032 | 0.0027 | 16.597 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.106 | 0.2492 | 5.3471 | 0.0026 | 0.0015 | 16.603 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1138 | 0.2911 | 5.3029 | 0.0092 | 0.0069 | 16.532 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.111 | 0.265 | 5.4922 | 0.006 | 0.0037 | 16.542 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1273 | 0.3199 | 5.1768 | 0.0051 | 0.0034 | 16.618 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1306 | 0.354 | 5.4953 | 0.0023 | 0.0014 | 16.763 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1173 | 0.2788 | 5.3682 | 0.0061 | 0.0049 | 16.983 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1192 | 0.2972 | 4.9728 | 0.0081 | 0.0043 | 18.625 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1218 | 0.2697 | 5.1063 | 0.0133 | 0.0095 | 16.955 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0968 | 0.2436 | 5.1976 | 0.0024 | 0.0015 | 15.954 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0986 | 0.2489 | 5.1284 | 0.0031 | 0.0029 | 15.332 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.123 | 0.3472 | 5.031 | 0.0032 | 0.0032 | 15.01 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1084 | 0.2725 | 6.0467 | 0.0028 | 0.0033 | 15.162 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | micro half split | 0.0637 | 0.9422 | 66.993 | 0.0003 | 0 | 6.6119 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0973 | 0.245 | 6.1807 | 0.0004 | 0.0003 | 15.252 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1014 | 0.2492 | 5.9751 | 0.0022 | 0.0018 | 15.408 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1222 | 0.28 | 5.5652 | 0.0031 | 0.0022 | 15.791 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1054 | 0.2683 | 5.2691 | 0.0074 | 0.0056 | 16.505 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1315 | 0.3698 | 5.8826 | 0.0046 | 0.0029 | 17.986 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1564 | 0.3424 | 7.7786 | 0.0092 | 0.0068 | 21.274 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2125 | 0.5839 | 9.4381 | 0.0127 | 0.0082 | 25.639 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0751 | 0.5064 | 2.3898 | 0.0036 | 0.0028 | 11.07 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1895 | 0.3945 | 1.7561 | 0.0098 | 0.0078 | 17.662 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2515 | 0.4751 | 1.7816 | 0.0213 | 0.0218 | 24.829 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.194 | 0.469 | 2.5634 | 0.0842 | 0.0362 | 29.907 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3071 | 0.6244 | 2.8065 | 0.2053 | 0.0763 | 32.834 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3797 | 1.7985 | 18.655 | 0.0318 | 0.0227 | 15.857 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.2307 | 1.585 | 9.0414 | 0.0328 | 0.0259 | 15.798 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8132 | 1.0571 | 5.8496 | 0.0184 | 0.0143 | 16.2 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.649 | 0.8297 | 3.8333 | 0.0175 | 0.0141 | 16.168 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3125 | 0.4108 | 2.4346 | 0.0041 | 0.0027 | 16.173 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1638 | 0.2117 | 1.9055 | 0.0036 | 0.0024 | 16.223 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0974 | 0.1446 | 1.73 | 0.0062 | 0.005 | 16.19 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1502 | 0.467 | 2.2681 | 0.0259 | 0.0151 | 23.811 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1692 | 0.5994 | 2.2436 | 0.0312 | 0.0209 | 24.136 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1657 | 0.6444 | 2.6413 | 0.019 | 0.0138 | 24.46 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1747 | 0.5138 | 1.8731 | 0.0469 | 0.0331 | 24.854 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1822 | 0.6808 | 2.4953 | 0.0359 | 0.0243 | 24.868 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4271 | 1.2421 | 2.4194 | 0.0361 | 0.0268 | 32.088 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1606 | 0.7374 | 1.3568 | 0.0367 | 0.0356 | 32.481 |
