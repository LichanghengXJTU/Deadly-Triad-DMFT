# V0261 macro and micro comparison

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
| All conditions | 104 | 0.14555 (102) | 0.41035 (102) | 3.2203 (102) | 0.0141 (102) | 0.00935 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.161 (16) | 0.5569 (16) | 2.3483 (16) | 0.02135 (16) | 0.0162 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.19055 (20) | 0.6749 (20) | 3.0435 (20) | 0.0326 (20) | 0.0208 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.1846 (12) | 0.4869 (12) | 2.3651 (12) | 0.03985 (12) | 0.02945 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.108 (14) | 0.28385 (14) | 4.87 (14) | 0.00325 (14) | 0.0027 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.1083 (14) | 0.2754 (14) | 5.0381 (14) | 0.0034 (14) | 0.0026 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.1418 (12) | 0.3548 (12) | 5.2807 (12) | 0.00675 (12) | 0.0038 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.17695 (14) | 0.5827 (14) | 2.5264 (14) | 0.0239 (14) | 0.01635 (14) |

## Paired measurements by condition

[Atlas](V0261_all_conditions_atlas.png) · [All observables and event times](V0261_grid_all_conditions_metrics.csv) · [Contrast panels](V0261_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1145 | 0.2593 | 6.0175 | 0.0041 | 0.0032 | 15.943 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1233 | 0.3307 | 6.3191 | 0.0058 | 0.0041 | 15.991 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1064 | 0.2694 | 3.7678 | 0.0044 | 0.0028 | 15.183 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0735 | 0.2273 | 2.1238 | 0.0095 | 0.0056 | 12.303 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1302 | 0.467 | 2.3759 | 0.0146 | 0.0157 | 22.999 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1937 | 0.5008 | 2.1428 | 0.0092 | 0.004 | 23.093 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1386 | 0.3735 | 2.8357 | 0.0176 | 0.0146 | 26.849 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1239 | 0.395 | 2.3208 | 0.0297 | 0.0181 | 24.489 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2316 | 1.0379 | 2.808 | 0.0898 | 0.0782 | 28.692 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1582 | 0.613 | 2.3179 | 0.0459 | 0.0372 | 28.826 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2125 | 0.6162 | 2.0543 | 0.0606 | 0.0514 | 29.574 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3625 | 0.8938 | 3.0561 | 0.1604 | 0.1244 | 26.006 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2132 | 0.6791 | 1.9343 | 0.025 | 0.0167 | 27.154 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1809 | 0.7502 | 2.0173 | 0.0197 | 0.0192 | 27.169 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1685 | 1.2641 | 1.9716 | 0.0513 | 0.0391 | 28.341 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1638 | 1.2787 | 3.0838 | 0.023 | 0.0117 | 24.988 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0973 | 0.2319 | 5.6258 | 0.0063 | 0.0053 | 15.599 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1685 | 0.3471 | 2.3007 | 0.0117 | 0.01 | 23.441 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1457 | 0.5702 | 2.2699 | 0.0236 | 0.0177 | 28.642 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1968 | 0.5943 | 1.9283 | 0.0613 | 0.0547 | 27.585 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0891 | 0.2328 | 5.4171 | 0.0084 | 0.007 | 15.23 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1695 | 0.5289 | 1.9741 | 0.0381 | 0.0323 | 21.767 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1378 | 0.8765 | 2.1018 | 0.0539 | 0.0407 | 26.25 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2554 | 0.7232 | 2.5979 | 0.0143 | 0.01 | 25.821 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1021 | 0.2637 | 6.048 | 0.0023 | 0.0013 | 16.351 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1843 | 0.5199 | 2.5718 | 0.0205 | 0.0087 | 23.358 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2054 | 1.0053 | 3.2319 | 0.0463 | 0.0289 | 29.511 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3341 | 1.3719 | 2.0137 | 0.0424 | 0.038 | 27.599 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1122 | 0.2707 | 4.0904 | 0.0042 | 0.0025 | 16.905 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1417 | 0.6266 | 2.8552 | 0.0392 | 0.0203 | 25.142 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3009 | 2.3509 | 3.9132 | 0.0271 | 0.0213 | 30.552 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.219 | 1.7154 | 2.4777 | 0.0201 | 0.0179 | 29.786 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 1.7337 | 2.0618 | 30.288 | 0.1693 | 0.0483 | 51.183 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 665 | 3 | 14 | micro half split | 0.301 | 1.1691 | 10.537 | 0.5258 | 0.2738 | 34.826 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 422 | 2 | 9 | micro half split | 0.2954 | 2.444 | 4.4132 | 0.3408 | 0.2211 | 52.666 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 543 | 3 | 11 | micro half split | 0.5878 | 2.2549 | 14.295 | 0.5348 | 0.392 | 56.498 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1924 | 0.4781 | 2.4042 | 0.0246 | 0.0134 | 23.622 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1212 | 0.356 | 2.6068 | 0.0457 | 0.0282 | 23.534 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2299 | 0.4957 | 2.3401 | 0.0315 | 0.0178 | 27.753 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1583 | 0.5371 | 1.8313 | 0.059 | 0.059 | 25.549 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2406 | 0.4705 | 2.6846 | 0.0139 | 0.008 | 24.065 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1721 | 0.3793 | 2.4327 | 0.0448 | 0.0307 | 23.911 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1861 | 0.5564 | 2.3487 | 0.0266 | 0.0178 | 28.041 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2104 | 0.7181 | 2.3815 | 0.0806 | 0.0623 | 25.881 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1557 | 0.3642 | 2.0464 | 0.0603 | 0.0508 | 24.879 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1831 | 0.5894 | 2.4901 | 0.0243 | 0.015 | 25.094 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2059 | 0.5457 | 1.9723 | 0.0349 | 0.0462 | 29.372 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1136 | 0.2065 | 1.3924 | 0.1143 | 0.0865 | 28.166 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1172 | 0.2972 | 7.9458 | 0.0022 | 0.0012 | 15.871 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1172 | 0.302 | 7.0383 | 0.003 | 0.0018 | 16.179 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1092 | 0.2956 | 6.0509 | 0.0023 | 0.0012 | 16.38 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1132 | 0.2592 | 5.7052 | 0.008 | 0.0061 | 16.447 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1064 | 0.2857 | 5.1412 | 0.0058 | 0.0042 | 16.507 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1015 | 0.271 | 5.0905 | 0.0099 | 0.0079 | 16.607 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1138 | 0.2488 | 4.297 | 0.0077 | 0.0062 | 16.74 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1238 | 0.282 | 3.9515 | 0.0064 | 0.0047 | 16.859 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1103 | 0.4184 | 9.6034 | 0.0031 | 0.0029 | 13.92 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.0866 | 0.3473 | 3.6893 | 0.0034 | 0.003 | 13.748 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1019 | 0.3399 | 4.1944 | 0.0035 | 0.0025 | 15.252 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1068 | 0.2588 | 4.5747 | 0.0016 | 0.001 | 15.929 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.0938 | 0.2262 | 4.6496 | 0.0018 | 0.0012 | 12.484 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0634 | 0.1821 | 4.4488 | 0.002 | 0.0009 | 9.1165 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.1052 | 0.2493 | 4.9619 | 0.004 | 0.0037 | 16.236 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.1026 | 0.2479 | 5.3292 | 0.0024 | 0.0013 | 16.264 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1261 | 0.2999 | 5.0394 | 0.0077 | 0.006 | 16.231 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1061 | 0.2631 | 5.0367 | 0.0042 | 0.0028 | 16.334 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1167 | 0.3098 | 4.6811 | 0.0032 | 0.002 | 16.528 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1163 | 0.3127 | 4.3395 | 0.0028 | 0.0019 | 16.897 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1105 | 0.2817 | 4.2786 | 0.0055 | 0.0047 | 17.443 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1551 | 0.3362 | 3.6328 | 0.0063 | 0.0026 | 19.223 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1343 | 0.2691 | 4.1259 | 0.01 | 0.007 | 17.004 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0951 | 0.2631 | 5.1282 | 0.0031 | 0.002 | 15.651 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0945 | 0.2375 | 5.4028 | 0.0036 | 0.0034 | 14.833 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1152 | 0.3624 | 5.4792 | 0.0019 | 0.0018 | 14.475 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0978 | 0.2634 | 7.1513 | 0.0025 | 0.0026 | 14.735 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | micro half split | 0.0636 | 0.9594 | 78.594 | 0.0002 | 0 | 6.3649 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0964 | 0.2352 | 5.6766 | 0.0002 | 0.0002 | 14.967 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0957 | 0.2333 | 5.5784 | 0.0028 | 0.0023 | 15.11 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1195 | 0.2807 | 5.4213 | 0.0035 | 0.0027 | 15.497 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1042 | 0.2699 | 5.1401 | 0.0057 | 0.0042 | 16.205 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1256 | 0.3271 | 5.4627 | 0.0044 | 0.003 | 17.714 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.158 | 0.3551 | 7.1736 | 0.0094 | 0.0076 | 21.137 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1992 | 0.5019 | 8.2625 | 0.0078 | 0.0034 | 25.833 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0754 | 0.4541 | 2.3214 | 0.0039 | 0.003 | 10.75 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.162 | 0.3545 | 1.9546 | 0.0162 | 0.0126 | 17.187 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.22 | 0.435 | 1.9957 | 0.039 | 0.0337 | 24.206 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2174 | 0.4661 | 2.4373 | 0.0705 | 0.0341 | 29.122 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3173 | 0.588 | 3.2087 | 0.1339 | 0.1265 | 32.018 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3448 | 1.7449 | 16.375 | 0.0276 | 0.0196 | 15.565 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1985 | 1.5394 | 7.7872 | 0.0322 | 0.0252 | 15.512 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7871 | 1.0202 | 5.1434 | 0.021 | 0.0164 | 15.941 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6337 | 0.8084 | 3.176 | 0.0158 | 0.0126 | 15.954 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3083 | 0.4023 | 1.8579 | 0.0063 | 0.0047 | 15.911 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1612 | 0.208 | 2.1747 | 0.0036 | 0.0024 | 15.971 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0919 | 0.1402 | 1.5212 | 0.0047 | 0.0036 | 15.927 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1454 | 0.4262 | 2.484 | 0.0101 | 0.005 | 23.204 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1803 | 0.5448 | 2.2595 | 0.0268 | 0.0163 | 23.721 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1661 | 0.5626 | 2.8551 | 0.0193 | 0.0133 | 23.908 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1736 | 0.496 | 1.9263 | 0.0395 | 0.0296 | 24.229 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1731 | 0.6028 | 2.5688 | 0.0304 | 0.0203 | 24.223 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.3947 | 1.2304 | 2.6253 | 0.0288 | 0.0181 | 30.831 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1449 | 0.7311 | 1.5089 | 0.0377 | 0.0443 | 31.359 |
