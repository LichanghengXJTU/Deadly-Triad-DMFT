# V0246 macro and micro comparison

Gaussian DMFT integrates observables over the predicted field law. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2. Each microscopic replica uses one rollout of B transitions per update (CUDA paths = 1, horizon = B). The R replicas evolve independently. Their average estimates the observables after the update.

Of 104 conditions, 102 have a paired checkpoint and 2 have none. The count with exactly one checkpoint is 0. Numerical failures affected 0 conditions.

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
| All conditions | 104 | 0.2256 (102) | 0.38755 (102) | 3.2186 (102) | 0.01515 (102) | 0.01075 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.30425 (16) | 0.5532 (16) | 2.2423 (16) | 0.0278 (16) | 0.01895 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.3681 (20) | 0.56615 (20) | 2.6784 (20) | 0.03395 (20) | 0.026 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.26605 (12) | 0.4595 (12) | 2.1287 (12) | 0.04205 (12) | 0.0286 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.16175 (14) | 0.2796 (14) | 5.8605 (14) | 0.0038 (14) | 0.00245 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.18675 (14) | 0.26355 (14) | 5.198 (14) | 0.00435 (14) | 0.00305 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.2447 (12) | 0.36905 (12) | 5.3502 (12) | 0.0089 (12) | 0.00595 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.27635 (14) | 0.651 (14) | 2.4143 (14) | 0.02735 (14) | 0.01875 (14) |

## Paired measurements by condition

[Atlas](V0246_all_conditions_atlas.png) · [All observables and event times](V0246_grid_all_conditions_metrics.csv) · [Contrast panels](V0246_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1834 | 0.2645 | 6.0448 | 0.0049 | 0.0037 | 45.833 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2293 | 0.3482 | 6.3195 | 0.0071 | 0.005 | 45.955 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1762 | 0.2624 | 3.7568 | 0.0046 | 0.0026 | 45.441 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1207 | 0.1853 | 2.4286 | 0.0097 | 0.0058 | 43.703 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1993 | 0.3989 | 2.2711 | 0.0204 | 0.0185 | 43.373 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.314 | 0.5464 | 2.0975 | 0.0198 | 0.0114 | 42.851 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2034 | 0.3744 | 2.5054 | 0.035 | 0.0149 | 52.594 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2019 | 0.3738 | 2.2135 | 0.0532 | 0.0362 | 49.147 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4216 | 1.0117 | 2.4766 | 0.0639 | 0.0626 | 64.355 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2945 | 0.56 | 1.8349 | 0.0506 | 0.0414 | 64.443 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3576 | 0.5716 | 1.2899 | 0.0916 | 0.0445 | 60.576 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6095 | 0.7861 | 2.0397 | 0.1416 | 0.1143 | 56.197 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3484 | 0.6608 | 1.849 | 0.0231 | 0.0164 | 63.283 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3322 | 0.7337 | 1.783 | 0.0231 | 0.0194 | 63.491 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3171 | 1.2869 | 1.7752 | 0.0529 | 0.0456 | 59.95 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3208 | 1.3282 | 2.6043 | 0.0325 | 0.0209 | 56.356 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2178 | 0.2302 | 5.2542 | 0.0077 | 0.0064 | 80.776 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3143 | 0.3579 | 1.9464 | 0.0125 | 0.01 | 118.08 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3642 | 0.5387 | 2.0192 | 0.0297 | 0.0287 | 131.69 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4008 | 0.5924 | 1.8346 | 0.0511 | 0.0488 | 94.081 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2262 | 0.2462 | 4.7435 | 0.0064 | 0.0055 | 77.136 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3885 | 0.4953 | 1.9719 | 0.0403 | 0.0343 | 104.86 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4479 | 0.8574 | 2.0551 | 0.0413 | 0.0366 | 107.72 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4593 | 0.7229 | 2.4944 | 0.0158 | 0.0118 | 75.773 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1519 | 0.2608 | 6.2724 | 0.0024 | 0.0015 | 34.121 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2768 | 0.5399 | 1.9864 | 0.0124 | 0.0074 | 33.507 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4289 | 0.9846 | 2.6765 | 0.0432 | 0.0303 | 65.089 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5614 | 1.369 | 1.9767 | 0.0435 | 0.0418 | 63.596 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1577 | 0.2666 | 4.5995 | 0.0049 | 0.0031 | 34.175 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1998 | 0.5308 | 2.6804 | 0.0322 | 0.0123 | 32.803 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5646 | 2.3366 | 3.9631 | 0.0357 | 0.0233 | 61.948 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.372 | 1.6706 | 2.4558 | 0.0202 | 0.0191 | 61.744 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.2333 | 0.5042 | 20.006 | 0.1403 | 0.1304 | 52.672 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.1518 | 0.6017 | 5.0845 | 0.9999 | 0.8288 | 38.508 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.3942 | 1.0094 | 4.0276 | 3.0129 | 2.6928 | 38.082 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.4413 | 1.3759 | 4.3203 | 2.4772 | 2.3159 | 37.347 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2664 | 0.4771 | 2.1462 | 0.0334 | 0.0174 | 33.18 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1653 | 0.3519 | 2.3329 | 0.0145 | 0.0061 | 33.153 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3414 | 0.5113 | 2.1228 | 0.0417 | 0.0213 | 37.772 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2077 | 0.4317 | 1.4189 | 0.0554 | 0.0472 | 35.084 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2683 | 0.4419 | 2.4708 | 0.014 | 0.0072 | 33.211 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.225 | 0.3683 | 2.5178 | 0.0456 | 0.0383 | 32.873 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2657 | 0.4974 | 1.7259 | 0.0252 | 0.0207 | 37.474 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3134 | 0.7965 | 2.1959 | 0.0424 | 0.0413 | 34.731 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1983 | 0.3522 | 1.9225 | 0.0481 | 0.0324 | 32.335 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.269 | 0.5443 | 2.1346 | 0.0354 | 0.0248 | 32.607 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2702 | 0.5464 | 1.6039 | 0.0879 | 0.0543 | 37.356 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1278 | 0.1932 | 1.3736 | 0.1234 | 0.0777 | 35.706 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1753 | 0.2905 | 7.7186 | 0.002 | 0.0009 | 34.218 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.168 | 0.2796 | 6.9967 | 0.0029 | 0.0018 | 34.174 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1718 | 0.3041 | 6.26 | 0.0026 | 0.0016 | 34.189 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1572 | 0.2528 | 6.0753 | 0.0083 | 0.0064 | 34.25 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1573 | 0.2802 | 5.6456 | 0.006 | 0.0041 | 34.064 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1627 | 0.2796 | 5.6152 | 0.0114 | 0.009 | 34.202 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1604 | 0.2561 | 4.8731 | 0.0074 | 0.006 | 34.135 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1608 | 0.2598 | 4.4529 | 0.0095 | 0.0072 | 34.091 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1905 | 0.3962 | 9.8166 | 0.0062 | 0.0051 | 57.982 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1699 | 0.3503 | 8.2653 | 0.0037 | 0.0023 | 48.748 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.166 | 0.3207 | 6.5268 | 0.0039 | 0.0026 | 39.427 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1578 | 0.2699 | 4.7661 | 0.0023 | 0.0016 | 32.386 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1533 | 0.2309 | 4.2437 | 0.0018 | 0.001 | 22.69 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.1262 | 0.1898 | 4.0105 | 0.0019 | 0.0008 | 19.302 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.2504 | 0.2504 | 5.1251 | 0.0042 | 0.0037 | 90.413 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.2119 | 0.2486 | 5.2953 | 0.0027 | 0.0012 | 68.362 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1969 | 0.2934 | 5.2571 | 0.0087 | 0.0063 | 45.651 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1494 | 0.2592 | 5.4738 | 0.0072 | 0.0042 | 29.292 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1565 | 0.3146 | 5.1346 | 0.0045 | 0.0028 | 21.289 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.151 | 0.3477 | 5.3885 | 0.0027 | 0.0015 | 17.807 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1251 | 0.262 | 5.2886 | 0.0089 | 0.0069 | 17.873 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.204 | 0.2804 | 4.949 | 0.007 | 0.0029 | 57.172 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1946 | 0.2605 | 5.1029 | 0.0114 | 0.0081 | 51.706 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.169 | 0.2392 | 5.1389 | 0.0032 | 0.0021 | 47.82 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1733 | 0.2499 | 5.0859 | 0.0034 | 0.0032 | 44.67 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.224 | 0.3414 | 4.87 | 0.0023 | 0.002 | 42.546 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1789 | 0.2651 | 5.4083 | 0.0026 | 0.0027 | 40.501 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1984 | 0.2842 | 35.599 | 0.1196 | 0.1035 | 38.395 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1633 | 0.2402 | 6.1221 | 0.0002 | 0.0001 | 43.246 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1695 | 0.2481 | 5.8644 | 0.0023 | 0.0019 | 43.54 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.194 | 0.2772 | 5.4689 | 0.0033 | 0.0025 | 44.04 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1823 | 0.2682 | 5.2315 | 0.0065 | 0.0048 | 45.835 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2369 | 0.3592 | 5.9057 | 0.007 | 0.0049 | 51.02 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2559 | 0.354 | 7.939 | 0.0108 | 0.0084 | 69.49 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3639 | 0.5042 | 9.1156 | 0.013 | 0.007 | 96.908 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2061 | 0.5005 | 2.3853 | 0.0038 | 0.003 | 32.107 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2525 | 0.3789 | 1.7213 | 0.0116 | 0.0101 | 32.389 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3367 | 0.4749 | 1.786 | 0.0325 | 0.0221 | 45.673 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3186 | 0.4608 | 2.4964 | 0.1753 | 0.1031 | 81.327 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5063 | 0.6126 | 2.4246 | 0.3138 | 0.1885 | 114.7 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5987 | 1.7963 | 19.275 | 0.0264 | 0.0183 | 46.323 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.4233 | 1.5905 | 9.3522 | 0.0335 | 0.0262 | 45.424 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9465 | 1.0633 | 5.9827 | 0.0222 | 0.0172 | 46.084 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7478 | 0.8329 | 3.8818 | 0.016 | 0.0128 | 45.578 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3648 | 0.4117 | 2.4215 | 0.0044 | 0.0028 | 45.807 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1886 | 0.2105 | 1.8144 | 0.0038 | 0.0024 | 45.77 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1225 | 0.1472 | 1.819 | 0.0034 | 0.0026 | 45.944 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2216 | 0.4641 | 2.3056 | 0.0266 | 0.0182 | 34.858 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2635 | 0.5928 | 2.2413 | 0.0281 | 0.0201 | 35.826 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2623 | 0.6257 | 2.5657 | 0.0284 | 0.0192 | 35.727 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2468 | 0.5038 | 1.8302 | 0.0641 | 0.0347 | 35.834 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.285 | 0.6763 | 2.4544 | 0.0461 | 0.0255 | 35.18 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.6328 | 1.238 | 2.407 | 0.0939 | 0.0812 | 59.821 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2677 | 0.7335 | 1.261 | 0.1134 | 0.0536 | 60.4 |
