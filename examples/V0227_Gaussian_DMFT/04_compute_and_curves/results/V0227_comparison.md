# V0227 macro and micro comparison

Gaussian DMFT integrates observables over the predicted field law. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2.

Of 104 conditions, 102 have a paired checkpoint and 2 have none. The count with exactly one checkpoint is 3. Numerical failures affected 0 conditions.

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
| All conditions | 104 | 0.3484 (102) | 0.4787 (102) | 3.5518 (102) | 0.19995 (102) | 0.1686 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.72115 (16) | 0.981 (16) | 2.5666 (16) | 0.636 (16) | 0.6622 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.57775 (20) | 0.95985 (20) | 3.3384 (20) | 0.353 (20) | 0.21365 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.4646 (12) | 0.7564 (12) | 1.76 (12) | 1.1079 (12) | 1.0768 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.1711 (14) | 0.27505 (14) | 5.7641 (14) | 0.0539 (14) | 0.09145 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.19065 (14) | 0.29845 (14) | 5.3058 (14) | 0.10985 (14) | 0.13225 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.29175 (12) | 0.41805 (12) | 5.3947 (12) | 0.08475 (12) | 0.19905 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.4883 (14) | 0.808 (14) | 1.7825 (14) | 0.15 (14) | 0.12975 (14) |

## Paired measurements by condition

[Atlas](V0227_all_conditions_atlas.png) · [All observables and event times](V0227_grid_all_conditions_metrics.csv) · [Contrast panels](V0227_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1836 | 0.259 | 6.2322 | 0.0435 | 0.0879 | 43.909 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1866 | 0.2726 | 6.1042 | 0.0672 | 0.0924 | 44.001 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1582 | 0.2399 | 3.4646 | 0.0231 | 0.0067 | 44.067 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1243 | 0.1934 | 2.5468 | 0.0401 | 0.0969 | 42.393 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3199 | 0.4442 | 1.3511 | 0.9584 | 0.8682 | 70.281 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7995 | 0.9839 | 2.6424 | 1.3942 | 1.2505 | 70.727 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6186 | 0.9221 | 1.3791 | 0.9521 | 1.0189 | 91.851 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8061 | 0.8763 | 0.9177 | 0.282 | 0.1489 | 97.716 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.786 | 1.0122 | 1.8104 | 0.5972 | 0.7307 | 195.97 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8498 | 1.3612 | 2.2714 | 1.285 | 0.8993 | 196.7 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5916 | 0.982 | 1.3628 | 2.7611 | 2.6711 | 193.9 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1169 | 1.3973 | 3.426 | 0.5903 | 0.1065 | 186.34 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6563 | 0.98 | 2.3894 | 0.6748 | 0.5937 | 175.37 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.2034 | 1.5036 | 2.5863 | 1.0745 | 1.0181 | 175.48 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.4094 | 2.3069 | 3.2057 | 1.8275 | 1.7572 | 174.2 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9868 | 1.4677 | 2.6455 | 0.5002 | 0.5148 | 169.2 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2916 | 0.3092 | 5.4417 | 0.09 | 0.1234 | 77.648 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3935 | 0.4693 | 1.3129 | 1.114 | 0.8884 | 83.438 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.7697 | 1.0044 | 3.6391 | 0.2728 | 0.1695 | 187.11 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.3133 | 1.7616 | 3.0378 | 0.3777 | 0.4018 | 182.52 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2985 | 0.3267 | 4.7405 | 0.0348 | 0.0503 | 74.327 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4574 | 0.5261 | 2.1287 | 1.0169 | 1.1016 | 92.219 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 2.1854 | 2.6336 | 2.6469 | 0.3283 | 0.4094 | 188.31 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.7726 | 2.5012 | 2.3206 | 0.3199 | 0.0965 | 178.65 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1702 | 0.2794 | 6.1646 | 0.1953 | 0.1771 | 32.936 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6799 | 0.9153 | 1.5268 | 1.0154 | 0.7908 | 72.664 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6152 | 0.8133 | 1.9902 | 0.7885 | 0.4987 | 200.67 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5705 | 1.2358 | 1.8314 | 0.1905 | 0.3444 | 169.88 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.157 | 0.2562 | 4.8253 | 0.0461 | 0.1192 | 32.993 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4083 | 0.5753 | 2.1544 | 0.615 | 0.9154 | 78.812 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.448 | 2.6165 | 4.4 | 0.5855 | 0.2502 | 201.39 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.3537 | 2.3007 | 2.9577 | 0.1778 | 0.0809 | 169.65 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.3629 | 0.5851 | 45.681 | 1.9877 | 2.7082 | 55.679 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 2 | 1 | 1 | gaussian pole | 0.7169 | 2.8385 | 8.3635 | 0.1146 | 0 | 81.966 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 1 | 1 | 1 | gaussian pole | 0.585 | 3.9164 | 7.4479 | 0.7695 | 0 | 81.362 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 4 | 1 | 1 | gaussian pole | 0.3997 | 5.2302 | 20.723 | 0.4261 | 0 | 43.5 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3497 | 0.4927 | 1.4322 | 1.2171 | 1.0098 | 72.504 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3471 | 0.4741 | 2.1867 | 0.0764 | 0.4678 | 72.974 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5414 | 0.9731 | 2.2513 | 0.2498 | 0.2778 | 93.256 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3304 | 0.4753 | 1.2579 | 0.9987 | 1.1437 | 99.82 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3698 | 0.805 | 2.349 | 0.2141 | 0.0761 | 72.547 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.485 | 0.7747 | 1.8649 | 1.262 | 1.2885 | 72.433 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5276 | 0.9217 | 2.1721 | 0.8033 | 0.5241 | 93.306 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.837 | 0.9235 | 1.1429 | 1.634 | 1.4778 | 100.46 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4248 | 0.6444 | 1.6551 | 0.9233 | 1.1997 | 78.602 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5899 | 0.7381 | 1.5698 | 1.2918 | 0.5245 | 78.099 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.0276 | 1.26 | 2.4375 | 2.8833 | 2.0244 | 99.127 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4442 | 0.6638 | 1.6037 | 3.7001 | 3.277 | 107.09 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2277 | 0.3375 | 7.6202 | 0.0138 | 0.0448 | 33.19 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1612 | 0.2607 | 6.7867 | 0.0103 | 0.0051 | 33.237 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1533 | 0.2357 | 6.1408 | 0.0397 | 0.0642 | 33.117 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1598 | 0.2645 | 5.8053 | 0.0767 | 0.1121 | 33.017 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1675 | 0.2751 | 5.7228 | 0.0681 | 0.1597 | 33.175 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2116 | 0.3969 | 5.6017 | 0.1461 | 0.1927 | 33.074 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1664 | 0.2684 | 4.8373 | 0.2261 | 0.3115 | 33.153 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1778 | 0.2908 | 4.878 | 0.165 | 0.1482 | 33.15 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.2297 | 0.4436 | 10.839 | 0.4878 | 0.5678 | 57.739 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.236 | 0.4821 | 9.5651 | 0.0235 | 0.0708 | 47.973 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1808 | 0.3077 | 6.5422 | 0.0392 | 0.0485 | 38.473 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1747 | 0.275 | 5.3908 | 0.1096 | 0.1187 | 31.017 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1575 | 0.221 | 4.315 | 0.0103 | 0.0097 | 21.782 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.131 | 0.1876 | 4.2897 | 0.001 | 0.0006 | 19.422 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.3057 | 0.3057 | 5.3215 | 0.197 | 0.2164 | 86.674 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.287 | 0.3354 | 5.2463 | 0.1995 | 0.1636 | 65.754 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.244 | 0.3327 | 5.2637 | 0.2258 | 0.154 | 44.18 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1509 | 0.2636 | 5.2901 | 0.1045 | 0.1007 | 28.29 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1977 | 0.3748 | 5.7374 | 0.0872 | 0.1395 | 21.333 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1369 | 0.28 | 5.3273 | 0.1999 | 0.1551 | 20.702 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1351 | 0.3524 | 5.3626 | 0.2 | 0.1677 | 21.134 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2353 | 0.3082 | 5.0957 | 0.2583 | 0.1789 | 55.178 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2305 | 0.3248 | 5.1508 | 0.0533 | 0.1078 | 49.262 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1671 | 0.2265 | 5.1766 | 0.0624 | 0.0526 | 45.551 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1836 | 0.2652 | 5.1407 | 0.1077 | 0.1223 | 42.813 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1791 | 0.2555 | 5.3477 | 0.0412 | 0.0485 | 40.469 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1714 | 0.2525 | 6.1883 | 0.0367 | 0.041 | 38.72 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2005 | 0.2912 | 13.568 | 0.112 | 0.125 | 37.103 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1682 | 0.2311 | 6.8211 | 0.0013 | 0.0012 | 41.806 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2209 | 0.3229 | 6.3435 | 0.011 | 0.0131 | 41.858 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2006 | 0.3026 | 5.4389 | 0.0736 | 0.0963 | 42.418 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1873 | 0.2651 | 5.3504 | 0.0927 | 0.0977 | 43.918 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1934 | 0.2733 | 5.7195 | 0.1721 | 0.2245 | 49.907 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2735 | 0.4061 | 7.3422 | 0.0768 | 0.1736 | 66.831 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.31 | 0.43 | 8.3842 | 0.2149 | 0.3482 | 95.131 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4583 | 0.6809 | 1.4858 | 0.0367 | 0.0375 | 69.294 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3199 | 0.4649 | 1.5788 | 0.3403 | 0.3676 | 69.616 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5539 | 0.6491 | 2.5888 | 0.076 | 0.2325 | 70.21 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3867 | 0.4959 | 1.6553 | 2.8807 | 3.6674 | 71.489 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.0215 | 1.1302 | 1.9949 | 3.3205 | 3.8545 | 101.54 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5652 | 1.7667 | 21.644 | 0.1321 | 0.135 | 44.204 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3838 | 1.556 | 10.135 | 0.0346 | 0.0133 | 43.384 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9166 | 1.0286 | 6.5867 | 0.0791 | 0.0848 | 44.377 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7154 | 0.7957 | 4.4967 | 0.0393 | 0.0801 | 44.123 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3647 | 0.4199 | 2.2348 | 0.0177 | 0.0079 | 43.832 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2064 | 0.252 | 1.6192 | 0.0276 | 0.0169 | 44.062 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1273 | 0.1743 | 2.2628 | 0.0469 | 0.016 | 44.27 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.542 | 0.9041 | 1.7274 | 0.1679 | 0.4564 | 69.891 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4346 | 0.8203 | 1.8376 | 1.0336 | 0.8756 | 71.667 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.3044 | 0.5957 | 1.5115 | 2.0061 | 1.4051 | 71.129 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4316 | 0.5386 | 1.458 | 1.2046 | 1.3011 | 71.952 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2745 | 0.4536 | 1.28 | 0.2549 | 0.1245 | 71.724 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.7914 | 1.3008 | 1.6973 | 0.9068 | 0.494 | 195.66 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.5485 | 1.1234 | 1.5369 | 2.1553 | 1.283 | 199.06 |
