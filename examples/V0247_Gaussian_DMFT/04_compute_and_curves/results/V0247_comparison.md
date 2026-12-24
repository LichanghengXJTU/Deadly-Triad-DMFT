# V0247 macro and micro comparison

Gaussian DMFT integrates observables over the predicted field law. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2. Each microscopic replica uses one rollout of B transitions per update (CUDA paths = 1, horizon = B). The R replicas evolve independently. Their average estimates the observables after the update.

Of 104 conditions, 102 have a paired checkpoint and 2 have none. The count with exactly one checkpoint is 1. Numerical failures affected 0 conditions.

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
| All conditions | 104 | 0.2274 (102) | 0.39995 (102) | 3.2944 (102) | 0.01175 (102) | 0.00825 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.30745 (16) | 0.5624 (16) | 2.132 (16) | 0.04165 (16) | 0.02615 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.3332 (20) | 0.59785 (20) | 2.7862 (20) | 0.0384 (20) | 0.0311 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.2677 (12) | 0.4902 (12) | 2.0538 (12) | 0.041 (12) | 0.0282 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.16075 (14) | 0.276 (14) | 5.8552 (14) | 0.0034 (14) | 0.0021 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.1806 (14) | 0.266 (14) | 5.2025 (14) | 0.0044 (14) | 0.0032 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.2447 (12) | 0.3698 (12) | 5.3828 (12) | 0.00605 (12) | 0.00365 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.2795 (14) | 0.65535 (14) | 2.4259 (14) | 0.021 (14) | 0.01495 (14) |

## Paired measurements by condition

[Atlas](V0247_all_conditions_atlas.png) · [All observables and event times](V0247_grid_all_conditions_metrics.csv) · [Contrast panels](V0247_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1836 | 0.2643 | 6.0332 | 0.005 | 0.004 | 45.748 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2279 | 0.3453 | 6.3559 | 0.0054 | 0.0038 | 45.891 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1748 | 0.261 | 3.7397 | 0.0041 | 0.0024 | 45.405 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.119 | 0.1832 | 2.4288 | 0.009 | 0.0052 | 43.593 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1969 | 0.3982 | 2.0795 | 0.0084 | 0.0047 | 42.876 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3097 | 0.5403 | 2.0448 | 0.0101 | 0.0045 | 42.391 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1853 | 0.3381 | 2.3929 | 0.0096 | 0.0083 | 52.213 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2085 | 0.381 | 2.1199 | 0.1113 | 0.0352 | 48.9 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.427 | 1.0527 | 2.5681 | 0.1506 | 0.1214 | 64.808 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3052 | 0.5845 | 1.8931 | 0.1363 | 0.0883 | 64.931 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.379 | 0.6442 | 1.5389 | 0.0769 | 0.047 | 60.891 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6028 | 0.7807 | 2.1441 | 0.4042 | 0.2813 | 56.526 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3764 | 0.7904 | 2.0856 | 0.0691 | 0.0387 | 65.969 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3726 | 0.7892 | 1.9873 | 0.0331 | 0.0171 | 66.177 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.345 | 1.3158 | 1.9207 | 0.0502 | 0.0454 | 61.758 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3159 | 1.3233 | 2.6797 | 0.1133 | 0.0454 | 58.149 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2178 | 0.2301 | 5.2544 | 0.0074 | 0.0063 | 80.554 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2974 | 0.3371 | 1.8217 | 0.0108 | 0.0081 | 116.14 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3636 | 0.5391 | 2.0385 | 0.0304 | 0.0138 | 131.51 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4289 | 0.627 | 1.9655 | 0.0548 | 0.0539 | 96.127 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2252 | 0.2454 | 4.7789 | 0.0077 | 0.0063 | 76.93 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3719 | 0.4789 | 1.9 | 0.0357 | 0.0307 | 104.2 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4375 | 0.8443 | 2.044 | 0.0411 | 0.035 | 107.42 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4677 | 0.7485 | 2.5557 | 0.0238 | 0.018 | 77.001 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.15 | 0.2556 | 6.2609 | 0.0025 | 0.0014 | 34.105 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2682 | 0.5365 | 1.8469 | 0.0523 | 0.0315 | 32.696 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4399 | 1.0712 | 2.849 | 0.1313 | 0.0812 | 66.739 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5973 | 1.422 | 2.3438 | 0.0892 | 0.0675 | 66.986 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1576 | 0.2675 | 4.6652 | 0.0051 | 0.0032 | 34.179 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1967 | 0.5352 | 2.7233 | 0.0303 | 0.0276 | 33.003 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.574 | 2.3488 | 3.9924 | 0.0701 | 0.0426 | 62.747 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.389 | 1.6977 | 2.5618 | 0.0298 | 0.0154 | 64.017 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.2872 | 0.5687 | 25.007 | 0.2122 | 0.2079 | 54.116 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.2473 | 0.8887 | 16.564 | 1.9027 | 1.7704 | 56.89 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 227 | 1 | 5 | micro half split | 0.3028 | 5.222 | 7.6674 | 2.006 | 1.2227 | 52.001 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.7396 | 1.9303 | 8.1096 | 4.1978 | 4.1478 | 48.308 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2645 | 0.4815 | 2.0555 | 0.0364 | 0.0166 | 32.447 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1604 | 0.3513 | 2.2602 | 0.0357 | 0.0221 | 32.403 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.337 | 0.5045 | 2.0301 | 0.0316 | 0.0171 | 37.237 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2093 | 0.4336 | 1.1981 | 0.1395 | 0.0604 | 34.594 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2709 | 0.443 | 2.3359 | 0.0112 | 0.005 | 32.538 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2228 | 0.3744 | 2.4828 | 0.0136 | 0.0097 | 32.199 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.272 | 0.5043 | 1.6841 | 0.0626 | 0.0338 | 36.977 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3142 | 0.7988 | 2.2114 | 0.137 | 0.065 | 34.523 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2155 | 0.4989 | 2.0521 | 0.0456 | 0.0319 | 32.535 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2727 | 0.5532 | 2.1522 | 0.034 | 0.0245 | 32.833 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2716 | 0.5573 | 1.6339 | 0.146 | 0.0857 | 37.504 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1263 | 0.1926 | 1.4234 | 0.1365 | 0.0736 | 35.894 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1712 | 0.2821 | 7.7937 | 0.0019 | 0.001 | 34.224 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1701 | 0.2838 | 7.0257 | 0.0026 | 0.0017 | 34.185 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1737 | 0.3101 | 6.2763 | 0.002 | 0.0009 | 34.229 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1571 | 0.2527 | 6.0878 | 0.0087 | 0.0067 | 34.261 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1581 | 0.2825 | 5.6226 | 0.0058 | 0.0039 | 34.084 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1558 | 0.2645 | 5.5399 | 0.0105 | 0.008 | 34.177 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1598 | 0.2582 | 4.8952 | 0.0079 | 0.0063 | 34.163 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.165 | 0.2647 | 4.4798 | 0.0081 | 0.0061 | 34.136 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1918 | 0.4017 | 9.9154 | 0.0046 | 0.0034 | 58.298 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1657 | 0.3414 | 8.3669 | 0.0039 | 0.0024 | 48.881 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1617 | 0.3095 | 6.5144 | 0.0029 | 0.0018 | 39.414 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1574 | 0.2699 | 4.8049 | 0.0017 | 0.0009 | 32.366 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1531 | 0.2308 | 4.3773 | 0.0023 | 0.0016 | 22.655 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.1253 | 0.1888 | 4.0584 | 0.0015 | 0.0006 | 19.33 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.2495 | 0.2495 | 5.1432 | 0.0033 | 0.0028 | 90.059 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.2119 | 0.2486 | 5.3086 | 0.0027 | 0.0017 | 68.135 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1947 | 0.2893 | 5.2483 | 0.008 | 0.0058 | 45.6 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1517 | 0.2652 | 5.4643 | 0.0057 | 0.0034 | 29.354 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.159 | 0.3185 | 5.1393 | 0.0055 | 0.0038 | 21.464 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.152 | 0.3486 | 5.4834 | 0.0024 | 0.0016 | 17.919 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1284 | 0.2668 | 5.366 | 0.0063 | 0.0051 | 18.115 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2046 | 0.2821 | 4.9366 | 0.0062 | 0.0025 | 56.835 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1936 | 0.2598 | 5.0329 | 0.0123 | 0.0088 | 51.47 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1698 | 0.2409 | 5.1723 | 0.0025 | 0.0015 | 47.73 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.172 | 0.2484 | 5.1228 | 0.0031 | 0.0029 | 44.608 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2269 | 0.3456 | 4.9566 | 0.0031 | 0.003 | 42.523 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1786 | 0.2646 | 5.2327 | 0.003 | 0.0035 | 40.478 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1826 | 0.2686 | 23.14 | 0.0754 | 0.066 | 38.392 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1635 | 0.2404 | 6.1443 | 0.0003 | 0.0003 | 43.246 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1694 | 0.248 | 5.9441 | 0.0021 | 0.0018 | 43.537 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1957 | 0.2794 | 5.5271 | 0.0029 | 0.0019 | 44.007 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1797 | 0.2654 | 5.2385 | 0.0073 | 0.0055 | 45.765 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2416 | 0.3693 | 5.8665 | 0.0048 | 0.0031 | 50.949 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2478 | 0.3427 | 7.6931 | 0.0085 | 0.0065 | 68.723 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4149 | 0.6019 | 9.4227 | 0.0129 | 0.0082 | 97.394 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2019 | 0.4915 | 2.2987 | 0.0018 | 0.0015 | 31.439 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2492 | 0.3703 | 1.6065 | 0.003 | 0.0029 | 31.698 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3341 | 0.471 | 1.6287 | 0.0088 | 0.0042 | 45.343 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3135 | 0.4539 | 2.5073 | 0.3822 | 0.2205 | 80.788 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5131 | 0.6182 | 2.5787 | 0.5711 | 0.3974 | 114 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.6004 | 1.7986 | 19.157 | 0.0329 | 0.0236 | 46.286 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.4175 | 1.5845 | 9.2837 | 0.0324 | 0.0256 | 45.363 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9408 | 1.0567 | 6.0088 | 0.0192 | 0.015 | 46.034 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7447 | 0.8294 | 3.9097 | 0.0183 | 0.0149 | 45.526 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3636 | 0.4107 | 2.466 | 0.0041 | 0.0026 | 45.74 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1879 | 0.2094 | 1.8971 | 0.0039 | 0.0027 | 45.704 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1197 | 0.142 | 1.7427 | 0.0058 | 0.0047 | 45.831 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2032 | 0.443 | 2.1581 | 0.0311 | 0.0151 | 34.844 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2515 | 0.5804 | 2.1426 | 0.0156 | 0.0126 | 35.814 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2641 | 0.6325 | 2.5698 | 0.0219 | 0.0149 | 35.726 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.248 | 0.5027 | 1.7775 | 0.0541 | 0.0313 | 35.883 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.283 | 0.6782 | 2.3857 | 0.0201 | 0.0098 | 35.202 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.6501 | 1.2591 | 2.5251 | 0.3224 | 0.2171 | 60.363 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.276 | 0.747 | 1.3479 | 0.1079 | 0.0855 | 60.991 |
