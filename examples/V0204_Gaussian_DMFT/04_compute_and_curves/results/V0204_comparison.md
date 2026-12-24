# V0204 macro and micro comparison

Gaussian DMFT integrates observables over the predicted field law. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2. The Gaussian auxiliary update in Step 08 matches the first two conditional moments. In cells with a zero-reward atom, Step 10 uses the sampled reward to separate paths that have only seen zero rewards from paths that have seen a nonzero reward. The solver carries the two masses and their moments separately.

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
| All conditions | 104 | 0.13055 (102) | 0.2025 (102) | 4.9313 (102) | 0.01715 (102) | 0.0121 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.1537 (16) | 0.3142 (16) | 3.6475 (16) | 0.0289 (16) | 0.02515 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.19 (20) | 0.47065 (20) | 4.3878 (20) | 0.0273 (20) | 0.02265 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.1232 (12) | 0.21785 (12) | 23.096 (12) | 0.0501 (12) | 0.03525 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.09935 (14) | 0.1613 (14) | 5.1659 (14) | 0.0054 (14) | 0.004 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.111 (14) | 0.1683 (14) | 4.6054 (14) | 0.0038 (14) | 0.00265 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.11635 (12) | 0.1891 (12) | 6.5142 (12) | 0.00745 (12) | 0.0059 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.1618 (14) | 0.33005 (14) | 5.1792 (14) | 0.0299 (14) | 0.01885 (14) |

## Paired measurements by condition

[Atlas](V0204_all_conditions_atlas.png) · [All observables and event times](V0204_grid_all_conditions_metrics.csv) · [Contrast panels](V0204_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.12 | 0.1787 | 5.4597 | 0.0028 | 0.002 | 26.038 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1218 | 0.1813 | 5.622 | 0.0018 | 0.0009 | 26.11 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1004 | 0.1435 | 3.7369 | 0.0056 | 0.0038 | 26.093 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1086 | 0.1685 | 2.3829 | 0.008 | 0.0059 | 25.17 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1294 | 0.189 | 20.315 | 0.0407 | 0.0322 | 24.986 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1353 | 0.2111 | 19.704 | 0.018 | 0.0122 | 24.991 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1277 | 0.1981 | 17.06 | 0.0267 | 0.0254 | 24.274 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1921 | 0.3233 | 21.926 | 0.0516 | 0.0365 | 22.344 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2169 | 0.5638 | 3.5582 | 0.0358 | 0.0256 | 36.5 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2773 | 0.4914 | 3.1064 | 0.1061 | 0.0844 | 36.522 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1823 | 0.3318 | 4.0188 | 0.0564 | 0.0398 | 28.404 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2368 | 0.4776 | 2.7821 | 0.0801 | 0.0702 | 26.747 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1721 | 0.4125 | 3.1894 | 0.0163 | 0.0109 | 34.424 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2578 | 0.462 | 2.9591 | 0.0426 | 0.0383 | 34.355 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1958 | 0.7021 | 1.8708 | 0.0311 | 0.0249 | 26.859 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1353 | 0.3051 | 2.1784 | 0.019 | 0.013 | 25.025 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1351 | 0.1429 | 4.6087 | 0.0023 | 0.0016 | 44.688 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1657 | 0.177 | 25.38 | 0.0197 | 0.0117 | 50.42 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3263 | 0.4912 | 2.6103 | 0.0382 | 0.0395 | 58.632 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2659 | 0.4926 | 3.0694 | 0.0306 | 0.0271 | 42.483 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1366 | 0.149 | 4.0156 | 0.0028 | 0.0021 | 42.193 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.154 | 0.1716 | 16.041 | 0.0221 | 0.0221 | 46.621 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2034 | 0.3476 | 2.5813 | 0.0276 | 0.0253 | 47.417 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2525 | 0.4661 | 2.5252 | 0.0095 | 0.006 | 33.676 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1011 | 0.1594 | 5.8504 | 0.0034 | 0.0026 | 19.949 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1131 | 0.1969 | 19.637 | 0.0359 | 0.0211 | 17.15 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4032 | 0.7948 | 3.3272 | 0.0696 | 0.0577 | 38.845 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2432 | 0.5694 | 2.9758 | 0.027 | 0.0232 | 35.541 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0979 | 0.1632 | 4.1668 | 0.0098 | 0.0068 | 19.948 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1124 | 0.2016 | 25.433 | 0.0968 | 0.0671 | 17.087 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1718 | 0.5206 | 2.949 | 0.0253 | 0.0177 | 36.062 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1766 | 0.4752 | 3.2228 | 0.0163 | 0.0141 | 33.345 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.3863 | 0.6992 | 44.32 | 0.3601 | 0.3816 | 53.8 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 6.3274 | 6.8662 | 48.142 | 3.8784 | 3.3911 | 39.311 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 7.5065 | 8.7026 | 18.212 | 7.7636 | 6.974 | 54.325 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 4.9429 | 5.9925 | 19.246 | 7.3058 | 6.2767 | 48.647 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1338 | 0.2725 | 21.743 | 0.0593 | 0.0391 | 17.044 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1093 | 0.2056 | 21.466 | 0.029 | 0.0156 | 17.071 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.118 | 0.2366 | 19.369 | 0.0304 | 0.0232 | 16.639 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1284 | 0.1751 | 22.858 | 0.0523 | 0.0376 | 15.707 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1085 | 0.2301 | 23.333 | 0.0479 | 0.029 | 17.056 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.101 | 0.1872 | 23.647 | 0.0126 | 0.0075 | 17.199 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1064 | 0.191 | 20.85 | 0.0913 | 0.0664 | 16.755 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1481 | 0.1811 | 25.152 | 0.0356 | 0.0316 | 15.591 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1012 | 0.1973 | 25.105 | 0.0727 | 0.062 | 17.207 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1434 | 0.2481 | 25.538 | 0.0929 | 0.0627 | 17.19 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2938 | 0.4267 | 22.062 | 0.0452 | 0.0329 | 16.754 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1936 | 0.268 | 26.167 | 0.0632 | 0.0678 | 15.573 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1092 | 0.173 | 7.2642 | 0.0031 | 0.0025 | 19.97 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1212 | 0.2141 | 6.2843 | 0.0055 | 0.0042 | 19.979 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0905 | 0.1514 | 5.711 | 0.0023 | 0.0012 | 20.025 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0957 | 0.1593 | 5.2993 | 0.0049 | 0.0038 | 19.987 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.103 | 0.1633 | 5.1424 | 0.01 | 0.0078 | 19.962 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0916 | 0.1556 | 4.8325 | 0.0022 | 0.001 | 19.962 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1054 | 0.1731 | 4.5262 | 0.0059 | 0.0047 | 19.963 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0899 | 0.1365 | 4.2113 | 0.0109 | 0.0082 | 19.993 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1963 | 0.4017 | 9.8502 | 0.014 | 0.012 | 58.367 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1473 | 0.2915 | 7.2157 | 0.0053 | 0.003 | 41.56 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1311 | 0.2638 | 5.1893 | 0.0061 | 0.0049 | 26.138 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0871 | 0.1417 | 4.3115 | 0.0093 | 0.0071 | 18.515 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.081 | 0.1397 | 4.0933 | 0.0014 | 0.0007 | 11.715 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0748 | 0.1112 | 3.6443 | 0.0018 | 0.001 | 9.556 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.1379 | 0.1379 | 4.3472 | 0.0036 | 0.0026 | 51.365 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.13 | 0.149 | 4.4076 | 0.0041 | 0.0027 | 38.862 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1216 | 0.178 | 4.6486 | 0.0067 | 0.0049 | 26.077 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.0922 | 0.1678 | 4.7149 | 0.0039 | 0.0026 | 16.843 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.0981 | 0.1978 | 4.834 | 0.0037 | 0.0024 | 12.617 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.0722 | 0.15 | 4.7119 | 0.0027 | 0.0015 | 10.407 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.0754 | 0.1754 | 4.5073 | 0.0044 | 0.0027 | 10.585 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1503 | 0.2127 | 4.587 | 0.0059 | 0.0035 | 37.849 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1233 | 0.1688 | 4.6239 | 0.0053 | 0.0037 | 30.914 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.123 | 0.1707 | 4.3549 | 0.0026 | 0.0021 | 26.787 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0938 | 0.1323 | 4.4474 | 0.0019 | 0.0014 | 24.157 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1004 | 0.1505 | 4.3867 | 0.0033 | 0.0033 | 22.56 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0856 | 0.1333 | 4.9332 | 0.0027 | 0.0021 | 21.031 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1361 | 0.1803 | 78.171 | 0.126 | 0.1101 | 20.051 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.089 | 0.1298 | 4.752 | 0.0001 | 0.0001 | 23.083 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1032 | 0.1534 | 4.4677 | 0.0028 | 0.0022 | 23.18 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0933 | 0.1345 | 4.7131 | 0.0031 | 0.0023 | 23.98 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1024 | 0.1458 | 4.832 | 0.0023 | 0.0015 | 25.957 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.138 | 0.2034 | 5.7532 | 0.0075 | 0.0062 | 32.139 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2448 | 0.3763 | 7.6682 | 0.0074 | 0.0056 | 50.01 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2565 | 0.3434 | 8.7694 | 0.0119 | 0.007 | 74.517 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0768 | 0.1572 | 3.3586 | 0.0025 | 0.0018 | 12.365 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0962 | 0.1748 | 7.2752 | 0.0228 | 0.0192 | 13.861 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1295 | 0.2052 | 25.01 | 0.0245 | 0.0159 | 25.898 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2318 | 0.2688 | 37.291 | 0.0708 | 0.0499 | 42.091 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4109 | 0.4285 | 36.798 | 0.0661 | 0.0457 | 52.462 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5885 | 1.782 | 10.643 | 0.0214 | 0.0153 | 26.128 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.434 | 1.6038 | 5.4291 | 0.0286 | 0.0225 | 25.898 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9459 | 1.0559 | 3.7315 | 0.018 | 0.0136 | 26.027 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7465 | 0.8302 | 2.947 | 0.0135 | 0.0108 | 26.068 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3641 | 0.4112 | 2.0445 | 0.0039 | 0.0032 | 26.061 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1921 | 0.2222 | 1.859 | 0.0043 | 0.0037 | 26.036 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0888 | 0.1009 | 1.4826 | 0.0049 | 0.0038 | 26.013 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1123 | 0.2077 | 24.097 | 0.081 | 0.05 | 20.655 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1107 | 0.1967 | 24.031 | 0.0312 | 0.0227 | 20.817 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1042 | 0.1786 | 24.18 | 0.0367 | 0.0153 | 20.475 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1315 | 0.2034 | 25.414 | 0.0876 | 0.0607 | 20.6 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1207 | 0.2489 | 24.302 | 0.033 | 0.0224 | 20.51 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2629 | 0.7953 | 4.2241 | 0.1679 | 0.1125 | 28.391 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1312 | 0.5473 | 4.9293 | 0.1445 | 0.1034 | 28.797 |
