# V0256 macro and micro comparison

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
| All conditions | 104 | 0.23735 (100) | 1.163 (100) | 4.8979 (100) | 0.00715 (100) | 0.0037 (100) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.332 (16) | 0.8015 (16) | 3.126 (16) | 0.0358 (16) | 0.0293 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.41885 (20) | 4.7488 (20) | 4.3757 (20) | 0.0136 (20) | 0.0073 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.17095 (12) | 3.1152 (12) | 5.3192 (12) | 0.0056 (12) | 0 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.20855 (14) | 1.5665 (14) | 5.9688 (14) | 0.00335 (14) | 0.00065 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.2125 (12) | 0.93065 (12) | 5.7232 (12) | 0.0027 (12) | 0.0008 (12) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.3884 (12) | 0.8143 (12) | 5.2057 (12) | 0.007 (12) | 0.00475 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.18465 (14) | 2.2254 (14) | 4.8159 (14) | 0.00975 (14) | 0.0074 (14) |

## Paired measurements by condition

[Atlas](V0256_all_conditions_atlas.png) · [All observables and event times](V0256_grid_all_conditions_metrics.csv) · [Contrast panels](V0256_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2209 | 0.4129 | 6.1892 | 0.0044 | 0.0032 | 28.507 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2428 | 0.4739 | 6.0612 | 0.0051 | 0.0035 | 28.512 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1906 | 0.3476 | 4.054 | 0.0048 | 0.0033 | 28.191 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1841 | 0.4101 | 2.9853 | 0.0124 | 0.0082 | 27.705 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2928 | 0.9468 | 5.319 | 0.061 | 0.0479 | 43.929 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3095 | 0.5666 | 3.3522 | 0.0092 | 0.0032 | 44.186 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4072 | 0.8445 | 4.0284 | 0.0483 | 0.0417 | 46.992 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2649 | 0.7908 | 3.3282 | 0.0613 | 0.0499 | 43.939 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5259 | 1.1917 | 3.0701 | 0.0639 | 0.0604 | 75.975 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4546 | 0.9639 | 2.8585 | 0.0447 | 0.044 | 75.971 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4658 | 0.7135 | 3.093 | 0.0495 | 0.0392 | 70.424 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3842 | 0.5792 | 2.9679 | 0.0568 | 0.0434 | 65.233 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3717 | 0.8122 | 2.6361 | 0.0372 | 0.0296 | 70.371 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3459 | 0.9861 | 2.7882 | 0.0282 | 0.0233 | 70.386 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4851 | 1.1462 | 1.249 | 0.0344 | 0.029 | 65.841 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3181 | 1.2481 | 3.159 | 0.0278 | 0.0192 | 62.351 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2988 | 0.4512 | 5.0363 | 0.007 | 0.006 | 63.004 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.6592 | 1.2664 | 3.5048 | 0.0175 | 0.0153 | 69.874 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.8671 | 2.3148 | 4.7996 | 0.054 | 0.0525 | 107.46 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.7402 | 1.212 | 4.1217 | 0.0679 | 0.0636 | 85.982 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4337 | 0.9054 | 4.1028 | 0.01 | 0.0086 | 52.524 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 5.7191 | 8.933 | 2.8771 | 0.0382 | 0.0328 | 415.44 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 4.2051 | 9.424 | 4.0455 | 0.0664 | 0.0543 | 491.25 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 2.2691 | 7.0724 | 2.7517 | 0.0172 | 0.0126 | 360.25 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1875 | 0.3995 | 6.0484 | 0.0037 | 0.002 | 24.312 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.412 | 0.7301 | 4.6296 | 0.0222 | 0.013 | 45.636 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6889 | 1.4283 | 4.02 | 0.0312 | 0.0233 | 77.557 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.72 | 1.976 | 3.1351 | 0.0703 | 0.0665 | 72.356 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1169 | 2.4252 | 3.1151 | 0.0007 | 0 | 12.597 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0648 | 12.322 | 4.874 | 0.0013 | 0 | 8.283 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0676 | 18.299 | 20.248 | 0.0056 | 0 | 6.1767 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0403 | 16.123 | 6.5601 | 0.0005 | 0 | 4.2732 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.4257 | 11.631 | 4.0206 | 0.0094 | 0 | 27.979 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.2394 | 105.95 | 7.5012 | 0.0288 | 0 | 21.841 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.1607 | 114.97 | 9.1698 | 0.0051 | 0 | 16.893 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.0976 | 88.95 | 8.9267 | 0.0072 | 0 | 11.407 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3964 | 0.821 | 3.7087 | 0.0246 | 0.022 | 48.971 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3943 | 0.7213 | 3.8423 | 0.0353 | 0.0279 | 48.952 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4071 | 1.0484 | 4.6509 | 0.0745 | 0.0545 | 51.984 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3436 | 0.7659 | 2.8877 | 0.0816 | 0.0697 | 49.219 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1256 | 2.3609 | 5.6047 | 0.0016 | 0 | 12.644 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1619 | 2.9927 | 5.7001 | 0.0037 | 0 | 12.676 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.18 | 3.2377 | 7.2748 | 0.0035 | 0 | 13.861 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1882 | 3.3354 | 6.786 | 0.0075 | 0 | 13.678 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0886 | 16.704 | 5.0336 | 0.0034 | 0 | 8.3321 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0639 | 11.753 | 5.7478 | 0.0014 | 0 | 8.3517 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0806 | 13.895 | 3.9638 | 0.0003 | 0 | 8.1644 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0303 | 5.5071 | 11.623 | 0.0123 | 0 | 7.6291 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2185 | 0.4366 | 8.593 | 0.0018 | 0.0009 | 29.655 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1825 | 0.3601 | 6.9569 | 0.0075 | 0.0059 | 25.463 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2129 | 0.543 | 6.1415 | 0.0023 | 0.0012 | 24.333 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2042 | 0.4736 | 6.1591 | 0.0046 | 0.0033 | 25.854 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1901 | 0.4725 | 5.796 | 0.0059 | 0.004 | 27.398 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3214 | 3.0478 | 7.0162 | 0.008 | 0 | 16.706 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1303 | 1.8877 | 4.0006 | 0.0037 | 0 | 13.971 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1312 | 2.7556 | 3.0298 | 0.0001 | 0 | 12.628 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.2261 | 5.3791 | 3.5038 | 0.0071 | 0.0009 | 28.204 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.175 | 4.0291 | 3.6247 | 0.003 | 0.0016 | 20.962 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 55 | 1 | 2 | theoretical horizon | 0.2742 | 4.6082 | 3.9828 | 0.0041 | 0.0001 | 15.273 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1408 | 1.6698 | 4.1202 | 0.0018 | 0.0004 | 13.488 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.2209 | 1.4632 | 14.918 | 0.001 | 0 | 17.732 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 50 | 1 | 1 | theoretical horizon | 0.2239 | 1.034 | 9.3121 | 0 | 0 | 25.867 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.4809 | 0.4809 | 5.4774 | 0.0048 | 0.0044 | 158.61 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.29 | 0.5175 | 5.5284 | 0.0044 | 0.0029 | 39.643 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2424 | 0.5445 | 5.7295 | 0.0068 | 0.0046 | 31.397 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 40 | 1 | 1 | theoretical horizon | 0.1531 | 2.0217 | 6.2026 | 0.004 | 0 | 12.553 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 20 | 1 | 1 | theoretical horizon | 0.1124 | 2.1057 | 7.7156 | 0.0022 | 0 | 9.7708 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 10 | 1 | 1 | theoretical horizon | 0.0727 | 1.8917 | 20.655 | 0.0013 | 0 | 8.7824 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.428 | 2.3329 | 8.7923 | 0.0013 | 0 | 41.267 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 30 | 1 | 1 | theoretical horizon | 0.2894 | 1.6724 | 5.6038 | 0.0018 | 0 | 29.198 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2119 | 0.4739 | 5.7169 | 0.0032 | 0.0021 | 28.556 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1993 | 0.4291 | 5.2835 | 0.0052 | 0.0049 | 25.313 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2131 | 0.5513 | 4.8743 | 0.0016 | 0.0016 | 24.166 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.1684 | 1.31 | 17.665 | 0.0007 | 0 | 16.449 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1547 | 0.4317 | 5.3785 | 0.0003 | 0.0002 | 19.098 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1411 | 0.3232 | 5.5856 | 0.002 | 0.0016 | 19.839 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2353 | 0.428 | 5.0329 | 0.0063 | 0.005 | 23.632 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2138 | 0.4721 | 5.5686 | 0.0051 | 0.0039 | 28.777 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3188 | 0.6541 | 7.5063 | 0.0063 | 0.004 | 36.524 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4706 | 0.7749 | 9.5404 | 0.0077 | 0.0045 | 64.397 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7363 | 1.174 | 9.8623 | 0.0098 | 0.0058 | 100.15 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3864 | 1.0125 | 3.7914 | 0.0028 | 0.002 | 55.159 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3904 | 0.8708 | 3.8307 | 0.0179 | 0.0154 | 58.113 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4459 | 0.8929 | 4.2622 | 0.0354 | 0.0289 | 58.249 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4456 | 0.8537 | 3.7982 | 0.1659 | 0.1288 | 58.373 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4903 | 1.0575 | 4.4359 | 0.0557 | 0.034 | 59.147 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.6896 | 2.0167 | 11.522 | 0.0327 | 0.0233 | 28.579 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3956 | 1.6917 | 5.6051 | 0.0373 | 0.0295 | 28.096 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9362 | 1.1521 | 4.7102 | 0.0243 | 0.0192 | 28.226 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7175 | 0.8475 | 2.8764 | 0.0134 | 0.0104 | 28.344 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3609 | 0.4295 | 2.211 | 0.0097 | 0.0076 | 28.402 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2137 | 0.3334 | 2.3098 | 0.0045 | 0.0028 | 28.337 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1412 | 0.2101 | 2.0014 | 0.0095 | 0.0076 | 28.333 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1002 | 2.434 | 7.7709 | 0.001 | 0.0009 | 11.867 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1994 | 4.6915 | 6.0785 | 0.0098 | 0.0009 | 12.034 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1259 | 3.037 | 5.8643 | 0.0014 | 0.0016 | 12.016 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1647 | 3.8946 | 5.9165 | 0.0048 | 0.0061 | 11.937 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1172 | 2.8552 | 4.9215 | 0.0097 | 0.0072 | 11.714 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1184 | 3.3532 | 3.7495 | 0.0126 | 0.0131 | 13.325 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1699 | 4.6056 | 3.8292 | 0.0191 | 0.002 | 13.998 |
