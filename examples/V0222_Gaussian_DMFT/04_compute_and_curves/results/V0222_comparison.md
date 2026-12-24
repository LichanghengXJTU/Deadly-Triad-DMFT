# V0222 macro and micro comparison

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
| All conditions | 104 | 0.35405 (102) | 0.53495 (102) | 3.9028 (102) | 0.21015 (102) | 0.1873 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.584 (16) | 0.89715 (16) | 2.3407 (16) | 0.6313 (16) | 0.6149 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.5596 (20) | 1.1563 (20) | 3.7294 (20) | 0.3417 (20) | 0.21705 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.4811 (12) | 0.7411 (12) | 1.831 (12) | 1.1832 (12) | 1.0766 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.17925 (14) | 0.2957 (14) | 5.7632 (14) | 0.05575 (14) | 0.1 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.19235 (14) | 0.3106 (14) | 5.0519 (14) | 0.1638 (14) | 0.15525 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.29815 (12) | 0.42155 (12) | 5.2325 (12) | 0.09095 (12) | 0.21595 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.5025 (14) | 0.8197 (14) | 2.125 (14) | 0.1906 (14) | 0.21865 (14) |

## Paired measurements by condition

[Atlas](V0222_all_conditions_atlas.png) · [All observables and event times](V0222_grid_all_conditions_metrics.csv) · [Contrast panels](V0222_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1962 | 0.2768 | 6.2278 | 0.0466 | 0.094 | 45.603 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.197 | 0.2884 | 6.0882 | 0.0676 | 0.0951 | 45.542 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1472 | 0.2184 | 3.3116 | 0.022 | 0.0037 | 45.569 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1185 | 0.1748 | 2.6658 | 0.0346 | 0.1155 | 43.798 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3575 | 0.4692 | 1.5406 | 1.0628 | 1.0464 | 77.173 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7417 | 0.9754 | 2.5641 | 1.4563 | 1.3507 | 78.013 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5148 | 0.7841 | 1.6548 | 1.1329 | 1.246 | 95.795 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7501 | 0.8529 | 1.8577 | 0.1849 | 0.1377 | 101.99 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5565 | 0.7928 | 1.8051 | 0.5483 | 0.6876 | 195.98 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1082 | 1.7706 | 2.1371 | 1.2517 | 0.865 | 196.31 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7463 | 1.1167 | 2.2363 | 2.5638 | 2.4907 | 193.7 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8579 | 1.1075 | 2.6827 | 0.6442 | 0.1361 | 186.01 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6115 | 0.9414 | 2.031 | 0.6184 | 0.5422 | 175.96 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9256 | 1.2959 | 2.445 | 1.0256 | 0.9649 | 176.3 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1777 | 1.973 | 3.8228 | 1.7323 | 1.6512 | 176.09 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4792 | 0.953 | 1.8779 | 0.3683 | 0.4124 | 169.19 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3116 | 0.3301 | 5.1571 | 0.0972 | 0.1345 | 80.886 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4884 | 0.5779 | 1.2865 | 1.2184 | 0.9661 | 115.84 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.6412 | 0.891 | 4.5421 | 0.2968 | 0.1837 | 186.33 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.874 | 1.4111 | 3.2329 | 0.3394 | 0.3599 | 182.85 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3137 | 0.3425 | 4.311 | 0.0389 | 0.0558 | 77.506 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.5696 | 0.6544 | 1.7954 | 1.0525 | 1.1288 | 105.09 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 2.1564 | 2.6049 | 2.9048 | 0.344 | 0.4246 | 188.65 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.7066 | 2.5403 | 2.2925 | 0.3226 | 0.1018 | 179.19 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1742 | 0.2791 | 6.0994 | 0.2021 | 0.1833 | 34.134 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.698 | 1.0147 | 1.982 | 1.3547 | 1.0855 | 77.811 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.0936 | 1.2979 | 1.7288 | 0.7565 | 0.4883 | 200.67 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6998 | 1.6343 | 2.5088 | 0.1833 | 0.3364 | 170.94 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1641 | 0.2703 | 4.4445 | 0.0385 | 0.1159 | 34.059 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4296 | 0.5984 | 1.5647 | 0.6313 | 0.9449 | 80.225 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.2296 | 2.4216 | 4.2259 | 0.5878 | 0.2504 | 202.18 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.1981 | 1.9503 | 2.8225 | 0.1875 | 0.0878 | 170.45 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.4799 | 0.6998 | 54.86 | 2.3134 | 3.1291 | 54.294 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 2 | 1 | 1 | gaussian pole | 0.5496 | 4.234 | 7.8997 | 0.1146 | 0 | 56.166 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 1 | 1 | 1 | gaussian pole | 0.3506 | 5.9175 | 7.7266 | 0.7695 | 0 | 51.057 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 48 | 1 | 1 | gaussian pole | 0.3384 | 8.6619 | 12.835 | 0.4261 | 0 | 29.08 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3311 | 0.5079 | 1.1965 | 1.1264 | 0.9814 | 78.082 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3405 | 0.494 | 2.2977 | 0.1372 | 0.5524 | 78.554 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4945 | 0.7167 | 1.5649 | 0.0275 | 0.123 | 96.196 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4793 | 0.706 | 1.2652 | 0.9937 | 1.1718 | 102.3 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3991 | 0.7795 | 2.2343 | 0.0927 | 0.1963 | 78.864 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4668 | 0.7655 | 1.8352 | 1.6184 | 1.5436 | 78.555 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5687 | 1.0161 | 2.1707 | 1.2558 | 0.8206 | 96.849 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.8289 | 0.947 | 1.9124 | 2.1319 | 1.8856 | 103.83 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4829 | 0.6887 | 1.8268 | 1.0237 | 1.2772 | 79.895 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7874 | 0.9429 | 1.4324 | 1.24 | 0.4936 | 79.63 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.114 | 1.491 | 2.8393 | 3.206 | 2.1811 | 100.45 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3902 | 0.562 | 1.2704 | 3.76 | 3.3146 | 105.81 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2217 | 0.32 | 7.5184 | 0.0142 | 0.0458 | 34.3 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1641 | 0.2571 | 6.6738 | 0.009 | 0.0044 | 34.278 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1563 | 0.2389 | 6.0451 | 0.0418 | 0.0662 | 34.177 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1749 | 0.2961 | 5.8267 | 0.0786 | 0.1167 | 34.041 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1757 | 0.2893 | 5.6997 | 0.0676 | 0.1665 | 34.322 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2294 | 0.4304 | 5.4347 | 0.1538 | 0.2058 | 34.336 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1743 | 0.2767 | 4.7016 | 0.2414 | 0.3338 | 34.274 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1877 | 0.3074 | 4.5823 | 0.1845 | 0.1626 | 34.208 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.2221 | 0.4175 | 11.095 | 0.502 | 0.5986 | 58.189 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.2462 | 0.5018 | 9.42 | 0.0282 | 0.0833 | 49.247 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1828 | 0.3105 | 6.2956 | 0.0439 | 0.0537 | 39.643 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1925 | 0.2953 | 5.0458 | 0.1135 | 0.1237 | 32.223 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1536 | 0.2198 | 4.0952 | 0.0104 | 0.0098 | 22.791 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.1363 | 0.1909 | 3.9827 | 0.0009 | 0.0006 | 19.855 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.3142 | 0.3142 | 4.8784 | 0.2115 | 0.2295 | 90.065 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.2976 | 0.3458 | 4.9661 | 0.2168 | 0.174 | 68.372 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2591 | 0.3647 | 5.0509 | 0.2427 | 0.1579 | 45.959 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1566 | 0.266 | 5.1781 | 0.1221 | 0.1172 | 29.013 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1854 | 0.3514 | 5.3676 | 0.0982 | 0.1526 | 21.398 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1451 | 0.2924 | 5.1849 | 0.2116 | 0.1587 | 20.902 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.133 | 0.3232 | 5.4217 | 0.2088 | 0.1735 | 21.071 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2381 | 0.3119 | 4.897 | 0.2904 | 0.1922 | 57.178 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2393 | 0.3335 | 4.9557 | 0.0598 | 0.1162 | 51.091 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1731 | 0.2312 | 4.8714 | 0.0639 | 0.0525 | 47.553 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1808 | 0.2546 | 4.8286 | 0.1164 | 0.1314 | 44.627 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1993 | 0.283 | 5.0529 | 0.0442 | 0.0526 | 42.303 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.179 | 0.2643 | 5.8003 | 0.0381 | 0.0429 | 40.439 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2159 | 0.3093 | 20.131 | 0.2055 | 0.2052 | 38.8 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1758 | 0.2397 | 6.4094 | 0.0013 | 0.0012 | 43.694 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2138 | 0.3033 | 5.8405 | 0.012 | 0.0142 | 43.582 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1988 | 0.2933 | 5.2995 | 0.0815 | 0.1056 | 44.165 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1854 | 0.2551 | 5.1654 | 0.0958 | 0.1002 | 45.809 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1994 | 0.2777 | 5.6446 | 0.1871 | 0.241 | 51.322 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2779 | 0.4068 | 7.2504 | 0.0861 | 0.1909 | 67.753 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3184 | 0.4363 | 8.3714 | 0.242 | 0.4017 | 95.495 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5698 | 1.0565 | 1.9573 | 0.0373 | 0.0378 | 79.814 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4667 | 0.6559 | 1.2551 | 0.3707 | 0.3969 | 79.383 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5708 | 0.7133 | 2.0027 | 0.0693 | 0.2489 | 78.793 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.517 | 0.6147 | 1.4896 | 3.1949 | 4.0563 | 81.184 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6908 | 0.7583 | 3.3979 | 3.1028 | 3.9227 | 114.15 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.608 | 1.8243 | 20.282 | 0.1386 | 0.1407 | 46.211 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.429 | 1.6083 | 9.7856 | 0.034 | 0.0132 | 45.13 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.949 | 1.0643 | 6.2094 | 0.0829 | 0.0894 | 45.978 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7418 | 0.828 | 4.4271 | 0.0436 | 0.087 | 45.695 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3735 | 0.4312 | 2.2489 | 0.0183 | 0.009 | 45.558 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2118 | 0.2621 | 1.444 | 0.0266 | 0.0157 | 45.668 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1259 | 0.1671 | 2.3419 | 0.051 | 0.0181 | 45.873 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4886 | 0.8337 | 1.4629 | 0.3514 | 0.902 | 77.175 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4538 | 0.8114 | 1.4521 | 1.2225 | 1.0438 | 78.259 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2511 | 0.4403 | 1.7175 | 2.6308 | 1.8501 | 77.776 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.5164 | 0.6289 | 1.3187 | 1.1362 | 1.3306 | 79.316 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2263 | 0.3865 | 1.3281 | 0.2426 | 0.2966 | 78.953 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.8924 | 1.3968 | 2.8055 | 0.8604 | 0.4772 | 195.43 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.5743 | 1.1897 | 2.001 | 2.0741 | 1.2141 | 198.95 |
