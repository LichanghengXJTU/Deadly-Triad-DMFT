# V0230 macro and micro comparison

NGQ-DMFT uses Q = 25600 particles. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2. Each particle carries its own state into the next batch. Trace norm averages the absolute trace. Dynamic M2 uses the first action of the next batch. Crossing one describes a single multiplier. A product over dependent steps requires its joint law.

Of 104 conditions, 100 have a paired checkpoint and 4 have none. The count with exactly one checkpoint is 44. Numerical failures affected 0 conditions.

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
| All conditions | 104 | 0.2758 (100) | 1.5717 (100) | 4.4482 (100) | 0.0064 (100) | 0.00315 (100) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.6684 (16) | 1.081 (16) | 2.6504 (16) | 0.0324 (16) | 0.02465 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.38005 (20) | 3.3157 (20) | 4.5096 (20) | 0.01095 (20) | 0.0049 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.15995 (12) | 3.2365 (12) | 4.6675 (12) | 0.00565 (12) | 0 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.22535 (14) | 1.653 (14) | 4.8544 (14) | 0.00385 (14) | 0.00025 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.30955 (12) | 1.1021 (12) | 5.6984 (12) | 0.0038 (12) | 0.0012 (12) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.6015 (12) | 1.0053 (12) | 3.9099 (12) | 0.0063 (12) | 0.0035 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.1603 (14) | 2.0186 (14) | 5.866 (14) | 0.0063 (14) | 0.00415 (14) |

## Paired measurements by condition

[Atlas](V0230_all_conditions_atlas.png) · [All observables and event times](V0230_grid_all_conditions_metrics.csv) · [Contrast panels](V0230_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1953 | 0.3846 | 5.8374 | 0.0028 | 0.002 | 28.165 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2117 | 0.3936 | 5.3861 | 0.0058 | 0.0043 | 28.118 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1795 | 0.3918 | 4.385 | 0.0028 | 0.0017 | 28.026 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1169 | 0.2126 | 4.6814 | 0.009 | 0.0078 | 27.222 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3581 | 0.6897 | 2.238 | 0.0255 | 0.0192 | 71.858 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7864 | 1.0648 | 3.1062 | 0.0271 | 0.0214 | 72.206 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7672 | 1.2856 | 2.6963 | 0.0328 | 0.0228 | 93.275 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.891 | 1.1892 | 2.5936 | 0.0446 | 0.0339 | 98.852 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.416 | 0.8075 | 2.1082 | 0.0508 | 0.0385 | 200.84 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.6096 | 2.358 | 2.9388 | 0.0301 | 0.0235 | 201.42 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7788 | 1.0973 | 1.4341 | 0.061 | 0.0476 | 199.15 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1092 | 1.4346 | 1.8645 | 0.0574 | 0.0506 | 190.78 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.981 | 1.3211 | 2.6045 | 0.032 | 0.0258 | 181.45 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5696 | 1.1358 | 1.7845 | 0.0427 | 0.0295 | 181.98 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.2761 | 2.6084 | 3.1715 | 0.096 | 0.0939 | 180.86 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4737 | 0.7786 | 1.2741 | 0.0525 | 0.0419 | 175.23 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2799 | 0.4527 | 4.1876 | 0.0064 | 0.0054 | 61.359 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4802 | 0.956 | 2.0174 | 0.0171 | 0.0126 | 66.57 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.6793 | 2.6715 | 4.1321 | 0.0178 | 0.0104 | 193.98 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.6838 | 1.5523 | 3.4404 | 0.06 | 0.052 | 191.11 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.3171 | 2.2571 | 17.048 | 0.0037 | 0.0031 | 71.41 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.057 | 3.96 | 9.2894 | 0.0286 | 0.0215 | 101.76 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 400 | 2 | 9 | macro half split | 1.7557 | 9.2746 | 4.7821 | 0.0175 | 0.0158 | 233.25 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.7301 | 6.1086 | 11.364 | 0.0562 | 0.0525 | 219.54 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1926 | 0.3921 | 5.1307 | 0.0057 | 0.0044 | 31.282 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6143 | 1.0862 | 3.1459 | 0.0293 | 0.023 | 77.67 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.1554 | 1.497 | 2.7169 | 0.0494 | 0.0329 | 210.77 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.1103 | 1.9772 | 3.1467 | 0.0756 | 0.065 | 181.58 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1004 | 2.4479 | 3.7427 | 0.0018 | 0 | 12.313 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 30 | 1 | 1 | micro half split | 0.0751 | 13.99 | 3.5554 | 0.0033 | 0 | 8.0151 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 30 | 1 | 1 | micro half split | 0.0472 | 12.51 | 11.251 | 0.0051 | 0 | 5.3232 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0466 | 17.749 | 5.4522 | 0.005 | 0 | 5.3397 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 16 | 1 | 1 | micro half split | 0.2362 | 7.3517 | 4.2371 | 0.0031 | 0 | 29.094 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 20 | 1 | 1 | macro half split | 0.1869 | 75.534 | 5.9624 | 0.0108 | 0 | 20.593 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 15 | 1 | 1 | micro half split | 0.1203 | 81.533 | 10.099 | 0.0111 | 0 | 14.113 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.1508 | 77.981 | 12.252 | 0.0038 | 0 | 14.168 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4341 | 0.7377 | 3.0057 | 0.0158 | 0.0096 | 82.8 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7049 | 1.1143 | 3.4073 | 0.0442 | 0.031 | 82.183 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 70 | 1 | 2 | micro half split | 0.2369 | 3.2714 | 7.2055 | 0.015 | 0.0038 | 16.627 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 80 | 1 | 2 | macro half split | 0.1075 | 1.5571 | 5.3571 | 0.0128 | 0.0001 | 15.442 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1964 | 3.7974 | 9.568 | 0.0048 | 0 | 12.071 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1753 | 3.2016 | 7.5027 | 0.0004 | 0 | 12.585 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1802 | 3.1667 | 4.5273 | 0.0049 | 0 | 14.009 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0782 | 1.4318 | 3.5316 | 0.0076 | 0 | 13.185 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0609 | 11.479 | 4.0674 | 0.0012 | 0 | 8.1109 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 30 | 1 | 1 | macro half split | 0.0618 | 11.405 | 7.2954 | 0.0029 | 0 | 8.0165 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 30 | 1 | 1 | micro half split | 0.1446 | 25.134 | 4.8077 | 0.0064 | 0 | 7.8968 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0238 | 4.2637 | 2.6403 | 0.0022 | 0 | 7.651 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2717 | 0.4115 | 9.4946 | 0.0045 | 0.0035 | 29.962 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1949 | 0.3778 | 7.6678 | 0.003 | 0.0019 | 25.604 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2888 | 0.4875 | 5.1756 | 0.0155 | 0.012 | 31.235 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2002 | 0.4652 | 5.0736 | 0.0037 | 0.0024 | 36.133 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.252 | 0.5422 | 4.0294 | 0.0124 | 0.0099 | 41.7 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3003 | 2.9506 | 4.5999 | 0.005 | 0 | 16.301 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2013 | 3.1173 | 3.6684 | 0.0005 | 0 | 13.669 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1239 | 2.9721 | 3.188 | 0.0029 | 0 | 12.409 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 17 | 1 | 1 | micro half split | 0.2494 | 6.7226 | 3.8415 | 0.004 | 0 | 28.353 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 42 | 1 | 1 | micro half split | 0.4492 | 11.117 | 6.1122 | 0.0055 | 0 | 20.801 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 55 | 1 | 2 | theoretical horizon | 0.1827 | 3.2762 | 4.1075 | 0.0077 | 0.0028 | 15.141 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1344 | 1.6532 | 4.6353 | 0.0013 | 0.0005 | 13.295 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1428 | 0.9639 | 8.3138 | 0.001 | 0 | 16.939 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 50 | 1 | 1 | theoretical horizon | 0.3536 | 1.6529 | 13.268 | 0.0005 | 0 | 26.204 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.6789 | 0.6789 | 3.9566 | 0.0089 | 0.0069 | 157.45 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.3608 | 0.6694 | 3.6397 | 0.0036 | 0.0024 | 46.76 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.46 | 0.7428 | 6.0103 | 0.0079 | 0.0071 | 47.068 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 30 | 1 | 1 | macro half split | 0.1178 | 1.6245 | 5.5431 | 0.0002 | 0 | 12.37 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 20 | 1 | 1 | theoretical horizon | 0.1338 | 2.589 | 9.4858 | 0.0013 | 0 | 9.8277 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 10 | 1 | 1 | theoretical horizon | 0.0793 | 2.118 | 33.001 | 0.0029 | 0 | 9.9701 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.3922 | 2.1496 | 9.3906 | 0.0068 | 0 | 41.226 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 30 | 1 | 1 | theoretical horizon | 0.4509 | 2.7075 | 5.4098 | 0.0016 | 0 | 28.25 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.3011 | 0.534 | 2.9571 | 0.004 | 0.003 | 39.479 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1837 | 0.4129 | 5.8537 | 0.0115 | 0.011 | 22.623 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.318 | 0.4972 | 5.3459 | 0.0042 | 0.0038 | 32.263 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.1864 | 1.4615 | 20.393 | 0.0005 | 0 | 16.555 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2365 | 0.3824 | 3.6679 | 0.0003 | 0.0002 | 38.247 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2688 | 0.515 | 3.6786 | 0.0019 | 0.0015 | 38.53 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2326 | 0.4829 | 3.5941 | 0.0031 | 0.0025 | 38.886 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5062 | 0.7321 | 17.19 | 0.0057 | 0.0044 | 41.16 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 210 | 1 | 5 | macro half split | 0.3347 | 1.9411 | 3.6338 | 0.0032 | 0.0012 | 34.078 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 90 | 1 | 2 | macro half split | 0.6782 | 2.8204 | 6.0589 | 0.0069 | 0.0026 | 61.103 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 20 | 1 | 1 | macro half split | 0.9706 | 2.7735 | 4.0388 | 0.0048 | 0 | 97.45 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6437 | 1.154 | 4.2405 | 0.0116 | 0.0097 | 84.272 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.635 | 0.9797 | 3.781 | 0.0238 | 0.0185 | 84.36 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5888 | 0.9381 | 4.5115 | 0.0624 | 0.0523 | 85.141 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6834 | 1.031 | 3.336 | 0.043 | 0.0208 | 81.882 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 70 | 1 | 2 | macro half split | 0.6142 | 2.972 | 5.5531 | 0.0261 | 0.0138 | 49.541 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.4951 | 1.9098 | 7.3783 | 0.0429 | 0.0315 | 28.029 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3005 | 1.5864 | 3.9345 | 0.0381 | 0.03 | 27.948 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8691 | 1.067 | 2.8137 | 0.0207 | 0.0158 | 28.264 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.689 | 0.818 | 2.5011 | 0.0167 | 0.0134 | 28.174 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3423 | 0.4494 | 1.282 | 0.0061 | 0.005 | 27.949 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2122 | 0.3744 | 1.7843 | 0.0045 | 0.0032 | 28.223 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1575 | 0.3284 | 1.7489 | 0.0056 | 0.0038 | 28.455 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1216 | 2.9644 | 6.9057 | 0.0156 | 0.0026 | 11.863 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 40 | 1 | 1 | macro half split | 0.1236 | 2.9467 | 5.8625 | 0.0015 | 0 | 11.675 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1396 | 3.4037 | 6.6063 | 0.0019 | 0.0011 | 11.712 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1318 | 3.1569 | 5.8695 | 0.0041 | 0.0045 | 11.676 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0883 | 2.1274 | 6.8759 | 0.0065 | 0.0072 | 11.612 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1568 | 4.3827 | 8.3711 | 0.0024 | 0.0008 | 12.94 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1631 | 4.4352 | 6.4057 | 0.0231 | 0.0013 | 13.485 |
