# V0258 macro and micro comparison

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
| All conditions | 104 | 0.18625 (100) | 0.8365 (100) | 5.3702 (100) | 0.0024 (100) | 0.00135 (100) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.27915 (16) | 0.6203 (16) | 2.8069 (16) | 0.00785 (16) | 0.006 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.1767 (20) | 1.2233 (20) | 5.2899 (20) | 0.00085 (20) | 0.00075 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.0999 (12) | 1.7202 (12) | 5.7614 (12) | 0.0016 (12) | 0 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.1285 (14) | 1.0972 (14) | 6.8544 (14) | 0.00085 (14) | 0.00015 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.1572 (12) | 0.78575 (12) | 6.8531 (12) | 0.00115 (12) | 0.00035 (12) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.20185 (12) | 0.47385 (12) | 5.2209 (12) | 0.0022 (12) | 0.0012 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.14405 (14) | 1.5864 (14) | 3.9079 (14) | 0.00465 (14) | 0.00325 (14) |

## Paired measurements by condition

[Atlas](V0258_all_conditions_atlas.png) · [All observables and event times](V0258_grid_all_conditions_metrics.csv) · [Contrast panels](V0258_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.198 | 0.3636 | 5.7844 | 0.0052 | 0.0043 | 24.294 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2115 | 0.4007 | 5.6537 | 0.0023 | 0.0015 | 24.377 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1766 | 0.3221 | 3.7775 | 0.0019 | 0.0011 | 24.213 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1575 | 0.3489 | 2.4499 | 0.0085 | 0.0066 | 23.501 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2212 | 0.8536 | 4.8013 | 0.0072 | 0.0054 | 30.091 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2138 | 0.393 | 2.8126 | 0.0041 | 0.003 | 30.242 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.274 | 0.5256 | 3.5288 | 0.0041 | 0.0037 | 35.495 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1951 | 0.66 | 4.0195 | 0.0071 | 0.005 | 32.561 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3609 | 0.9365 | 2.3943 | 0.0258 | 0.0246 | 66.522 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3433 | 0.7556 | 2.0837 | 0.0272 | 0.0259 | 66.431 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3192 | 0.48 | 1.8622 | 0.0192 | 0.0161 | 63.699 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4197 | 0.5806 | 1.8646 | 0.0302 | 0.0245 | 58.134 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3511 | 0.7127 | 2.3756 | 0.018 | 0.0138 | 65.855 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2843 | 0.918 | 2.8012 | 0.0288 | 0.0235 | 65.991 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4349 | 1.0923 | 1.3626 | 0.0072 | 0.0028 | 62.75 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3108 | 1.2407 | 3.0021 | 0.0375 | 0.0288 | 59.343 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1989 | 0.3186 | 5.3968 | 0.0035 | 0.003 | 36.923 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2377 | 0.4936 | 2.7222 | 0.003 | 0.0025 | 26.418 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3658 | 0.8902 | 3.1722 | 0.0059 | 0.0054 | 63.396 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4733 | 0.8194 | 2.3382 | 0.0228 | 0.0207 | 62.546 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1196 | 0.3273 | 5.402 | 0.0006 | 0.0005 | 18.614 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2228 | 0.5709 | 3.1527 | 0.0007 | 0.0006 | 25.413 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3704 | 1.1194 | 2.172 | 0.0018 | 0.0014 | 57.623 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2491 | 0.6059 | 1.7479 | 0.001 | 0.0009 | 57.743 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1608 | 0.3322 | 5.4732 | 0.0033 | 0.0022 | 21.314 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1926 | 0.4622 | 3.9508 | 0.0129 | 0.0116 | 32.745 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6712 | 1.4205 | 3.8631 | 0.0517 | 0.0488 | 70.395 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6493 | 1.8294 | 3.1878 | 0.0468 | 0.0445 | 68.324 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0143 | 1.3272 | 7.5187 | 0 | 0 | 1.3512 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0209 | 4.0742 | 5.8939 | 0 | 0 | 0.99398 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0508 | 14.574 | 21.864 | 0.0002 | 0 | 1.3463 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0128 | 5.5196 | 8.0061 | 0.0003 | 0 | 0.8873 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.0034 | 2.2957 | 5.183 | 0 | 0 | 0.29018 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.0024 | 2.7365 | 11.721 | 0.0001 | 0 | 0.25477 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.0039 | 4.8346 | 8.7717 | 0.0004 | 0 | 0.44317 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.0029 | 7.1961 | 11.594 | 0.0001 | 0 | 0.21909 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2413 | 0.5806 | 3.5956 | 0.0053 | 0.0052 | 32.622 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.188 | 0.4397 | 3.3718 | 0.0029 | 0.0021 | 32.531 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3685 | 0.9861 | 4.8898 | 0.0148 | 0.0111 | 38.214 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2735 | 0.7052 | 2.4597 | 0.014 | 0.0126 | 35.595 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0987 | 1.8559 | 6.921 | 0.0017 | 0 | 9.9642 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0876 | 1.6206 | 5.559 | 0.0005 | 0 | 10.042 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1011 | 1.8197 | 5.9639 | 0.0015 | 0 | 11.561 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.18 | 3.1901 | 7.8172 | 0.0025 | 0 | 11.594 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0109 | 2.0985 | 6.9582 | 0.0002 | 0 | 1.0105 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.014 | 2.6107 | 8.2492 | 0.0001 | 0 | 1.019 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0106 | 1.9064 | 7.8503 | 0 | 0 | 1.2158 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0027 | 0.5043 | 2.6586 | 0.0001 | 0 | 1.1532 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2093 | 0.4115 | 8.1087 | 0.0025 | 0.0016 | 28.714 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1718 | 0.3469 | 6.4372 | 0.0036 | 0.0027 | 23.638 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1926 | 0.5174 | 5.7005 | 0.004 | 0.0029 | 21.336 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1845 | 0.465 | 5.7348 | 0.0075 | 0.0056 | 21.591 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1558 | 0.3846 | 5.2853 | 0.0055 | 0.0041 | 21.803 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1012 | 1.0734 | 8.4651 | 0.001 | 0 | 11.463 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0565 | 1.1094 | 6.7245 | 0.0003 | 0 | 6.3508 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0139 | 1.2752 | 7.367 | 0.0001 | 0 | 1.371 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.0338 | 2.2096 | 6.1537 | 0.0003 | 0 | 2.4905 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.0352 | 1.5777 | 6.9842 | 0.0007 | 0.0004 | 3.1865 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 55 | 1 | 2 | theoretical horizon | 0.0663 | 1.5558 | 6.2881 | 0.0002 | 0.0001 | 5.2808 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0993 | 1.3395 | 7.2006 | 0.0003 | 0.0002 | 8.4607 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.2107 | 1.4422 | 15.989 | 0.0004 | 0 | 16.741 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 50 | 1 | 1 | theoretical horizon | 0.232 | 1.0849 | 9.9956 | 0.0017 | 0 | 25.979 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.3321 | 0.3321 | 5.3672 | 0.0016 | 0.0012 | 100.4 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.1896 | 0.3666 | 5.3732 | 0.0041 | 0.0032 | 22.581 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1648 | 0.388 | 5.2993 | 0.0034 | 0.0026 | 20.537 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 40 | 1 | 1 | theoretical horizon | 0.1127 | 1.7161 | 8.4092 | 0.0013 | 0 | 8.0227 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 20 | 1 | 1 | theoretical horizon | 0.0744 | 1.6121 | 13.954 | 0.0005 | 0 | 7.1307 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 10 | 1 | 1 | theoretical horizon | 0.0579 | 1.7462 | 29.861 | 0.0004 | 0 | 7.4833 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.3749 | 2.3349 | 14.837 | 0.0001 | 0 | 30.066 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 30 | 1 | 1 | theoretical horizon | 0.2302 | 1.4719 | 7.9132 | 0.001 | 0 | 19.907 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1496 | 0.3803 | 5.5938 | 0.0026 | 0.0019 | 20.252 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1372 | 0.2956 | 5.7931 | 0.0014 | 0.0013 | 18.202 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1777 | 0.4659 | 5.3247 | 0.0008 | 0.0007 | 18.264 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.1366 | 1.1056 | 24.708 | 0.0001 | 0 | 13.939 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1537 | 0.4307 | 5.3986 | 0.0001 | 0.0001 | 19.065 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1346 | 0.314 | 5.6262 | 0.0007 | 0.0005 | 19.176 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1972 | 0.3781 | 5.165 | 0.0008 | 0.0006 | 19.562 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1473 | 0.3724 | 5.2768 | 0.002 | 0.0013 | 20.406 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1968 | 0.4969 | 5.3778 | 0.0024 | 0.0011 | 22.901 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2065 | 0.4508 | 5.68 | 0.004 | 0.0023 | 28.7 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3097 | 0.6753 | 6.7995 | 0.0151 | 0.0127 | 35.296 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1749 | 0.5496 | 3.1202 | 0.0004 | 0.0004 | 27.516 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2425 | 0.5851 | 3.1063 | 0.0009 | 0.0009 | 28.889 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.295 | 0.5504 | 3.3976 | 0.0039 | 0.0032 | 29.22 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2234 | 0.4409 | 3.1166 | 0.0044 | 0.0026 | 29.81 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2801 | 0.6829 | 4.164 | 0.0252 | 0.0204 | 33.957 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5674 | 1.8659 | 12.444 | 0.0123 | 0.0087 | 24.493 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3396 | 1.6272 | 5.9443 | 0.0209 | 0.0163 | 24.019 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8681 | 1.0535 | 4.6896 | 0.0131 | 0.0103 | 24.238 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6916 | 0.8157 | 2.8897 | 0.0136 | 0.0106 | 24.251 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3399 | 0.408 | 2.3675 | 0.0044 | 0.0033 | 24.267 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2035 | 0.3262 | 2.3509 | 0.0035 | 0.0025 | 24.231 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1114 | 0.1742 | 1.9318 | 0.0142 | 0.0112 | 24.12 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0652 | 1.5828 | 5.5872 | 0.0004 | 0.0004 | 7.1254 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1171 | 2.7584 | 3.6219 | 0.0007 | 0.0008 | 7.3952 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0892 | 2.1536 | 6.541 | 0.0024 | 0.0012 | 7.1766 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0585 | 1.3848 | 4.8886 | 0.0009 | 0.0009 | 7.4176 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0653 | 1.59 | 4.1072 | 0.0005 | 0.0005 | 7.1534 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1036 | 2.9374 | 3.7087 | 0.0049 | 0.0037 | 11.662 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.171 | 4.6422 | 3.626 | 0.0093 | 0.0032 | 12.254 |
