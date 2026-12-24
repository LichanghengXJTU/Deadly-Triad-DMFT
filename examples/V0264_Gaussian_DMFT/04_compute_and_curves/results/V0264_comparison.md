# V0264 macro and micro comparison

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
| All conditions | 104 | 0.14355 (102) | 0.4133 (102) | 3.5484 (102) | 0.0166 (102) | 0.0099 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.161 (16) | 0.54795 (16) | 2.3668 (16) | 0.02095 (16) | 0.0158 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.1703 (20) | 0.6801 (20) | 2.9131 (20) | 0.0301 (20) | 0.0212 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.1879 (12) | 0.484 (12) | 2.3898 (12) | 0.04055 (12) | 0.0276 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.1083 (14) | 0.2873 (14) | 4.8187 (14) | 0.00455 (14) | 0.0033 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.10935 (14) | 0.27635 (14) | 4.9098 (14) | 0.00315 (14) | 0.0029 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.1386 (12) | 0.35055 (12) | 5.2008 (12) | 0.0075 (12) | 0.0057 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.18145 (14) | 0.5869 (14) | 2.487 (14) | 0.02235 (14) | 0.0159 (14) |

## Paired measurements by condition

[Atlas](V0264_all_conditions_atlas.png) · [All observables and event times](V0264_grid_all_conditions_metrics.csv) · [Contrast panels](V0264_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1153 | 0.2591 | 5.8708 | 0.0042 | 0.0036 | 15.938 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1241 | 0.3284 | 6.2285 | 0.0043 | 0.0029 | 15.98 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1051 | 0.2678 | 3.7364 | 0.0037 | 0.0023 | 15.208 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0718 | 0.2249 | 2.0468 | 0.0087 | 0.0049 | 12.412 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1303 | 0.4665 | 2.3672 | 0.0187 | 0.0153 | 23.024 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1943 | 0.5013 | 2.1754 | 0.0102 | 0.0077 | 23.113 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1381 | 0.3597 | 2.8363 | 0.0166 | 0.0118 | 26.847 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1254 | 0.3954 | 2.3665 | 0.0232 | 0.0127 | 24.507 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2247 | 1.0098 | 2.6098 | 0.0764 | 0.0667 | 27.898 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1539 | 0.5969 | 2.0917 | 0.0403 | 0.0328 | 28.042 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2065 | 0.5946 | 1.7821 | 0.045 | 0.041 | 29.138 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3607 | 0.8854 | 2.7 | 0.1255 | 0.0972 | 25.272 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2217 | 0.7202 | 2.1798 | 0.0363 | 0.0221 | 28.211 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1899 | 0.7717 | 2.317 | 0.0166 | 0.0176 | 28.236 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1726 | 1.2707 | 2.2025 | 0.0548 | 0.0365 | 28.855 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1681 | 1.2868 | 3.6274 | 0.0429 | 0.0163 | 25.681 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0972 | 0.2317 | 5.5767 | 0.0056 | 0.0047 | 15.559 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1682 | 0.3405 | 2.3006 | 0.0122 | 0.0083 | 23.404 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1442 | 0.5545 | 2.1315 | 0.0231 | 0.0198 | 28.114 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2031 | 0.6085 | 1.9982 | 0.0825 | 0.0718 | 28.072 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0875 | 0.2323 | 5.4185 | 0.0086 | 0.0072 | 15.183 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1608 | 0.5212 | 1.9526 | 0.0384 | 0.0322 | 21.719 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1276 | 0.8525 | 2.048 | 0.0453 | 0.0347 | 25.822 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2538 | 0.7345 | 2.6207 | 0.0175 | 0.0119 | 26.175 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1027 | 0.2597 | 5.8915 | 0.0025 | 0.0014 | 16.37 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1846 | 0.5208 | 2.5504 | 0.0307 | 0.0115 | 23.382 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.205 | 0.9932 | 2.979 | 0.0381 | 0.0241 | 28.722 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3467 | 1.3966 | 2.2595 | 0.0508 | 0.043 | 28.803 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.114 | 0.2735 | 4.0575 | 0.0053 | 0.0035 | 16.932 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1409 | 0.6257 | 2.8473 | 0.0295 | 0.0106 | 25.055 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2968 | 2.3423 | 3.8433 | 0.0242 | 0.0226 | 29.956 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2214 | 1.7215 | 2.4984 | 0.0243 | 0.0175 | 30.288 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 521 | 3 | 11 | micro half split | 0.2541 | 0.8137 | 29.6 | 0.256 | 0.1265 | 37.092 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 454 | 2 | 10 | micro half split | 0.1724 | 1.494 | 6.0054 | 3.2367 | 2.7135 | 36.472 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 428 | 2 | 9 | micro half split | 0.2597 | 2.3273 | 9.263 | 3.9502 | 3.3773 | 54.749 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 220 | 1 | 5 | micro half split | 0.1069 | 5.2443 | 7.2835 | 2.2795 | 1.7495 | 12.575 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1946 | 0.477 | 2.4037 | 0.0295 | 0.0144 | 23.626 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1265 | 0.3649 | 2.6289 | 0.0433 | 0.025 | 23.538 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2277 | 0.491 | 2.3115 | 0.0213 | 0.0064 | 27.749 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1641 | 0.5438 | 1.8303 | 0.0486 | 0.0513 | 25.547 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2403 | 0.4664 | 2.6587 | 0.0398 | 0.0275 | 24.046 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1766 | 0.3815 | 2.4738 | 0.0413 | 0.0271 | 23.902 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1935 | 0.5631 | 2.3893 | 0.0397 | 0.0277 | 28.016 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.213 | 0.7212 | 2.3903 | 0.0511 | 0.0361 | 25.854 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1469 | 0.3708 | 2.0901 | 0.0511 | 0.0448 | 24.799 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1823 | 0.5879 | 2.4546 | 0.0232 | 0.0138 | 25.025 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2064 | 0.5474 | 1.9675 | 0.0354 | 0.0428 | 29.307 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1129 | 0.2051 | 1.3959 | 0.1083 | 0.0803 | 28.113 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1161 | 0.2904 | 7.8326 | 0.0026 | 0.0017 | 15.881 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1188 | 0.3056 | 6.8683 | 0.0031 | 0.002 | 16.198 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1095 | 0.3005 | 5.9099 | 0.0021 | 0.0011 | 16.405 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1138 | 0.2598 | 5.5793 | 0.0078 | 0.0059 | 16.469 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1057 | 0.2864 | 4.9892 | 0.0057 | 0.0041 | 16.533 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0982 | 0.2568 | 4.9835 | 0.0088 | 0.0067 | 16.627 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1141 | 0.2519 | 4.2241 | 0.007 | 0.0056 | 16.761 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1292 | 0.2882 | 3.9362 | 0.006 | 0.0048 | 16.88 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.112 | 0.4245 | 11.551 | 0.0153 | 0.0127 | 13.937 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.0847 | 0.3391 | 3.9953 | 0.0063 | 0.0053 | 13.823 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1023 | 0.3319 | 4.1134 | 0.0026 | 0.0019 | 15.274 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1071 | 0.2595 | 4.5417 | 0.0034 | 0.0025 | 15.925 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.0934 | 0.2261 | 4.6539 | 0.0024 | 0.0017 | 12.471 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0628 | 0.181 | 4.425 | 0.0016 | 0.0006 | 9.1044 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.1047 | 0.2487 | 4.8991 | 0.0032 | 0.0028 | 16.184 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.1029 | 0.2477 | 5.2394 | 0.0019 | 0.0008 | 16.239 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1254 | 0.2957 | 4.9205 | 0.0079 | 0.0063 | 16.237 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1065 | 0.2665 | 4.8923 | 0.0037 | 0.0024 | 16.374 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1174 | 0.3114 | 4.5675 | 0.0047 | 0.0034 | 16.6 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1161 | 0.3119 | 4.2326 | 0.0031 | 0.0023 | 17.028 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1122 | 0.2829 | 4.1736 | 0.0028 | 0.0024 | 17.659 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1579 | 0.3406 | 3.6123 | 0.0066 | 0.0035 | 19.191 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1349 | 0.2698 | 3.9802 | 0.0117 | 0.0083 | 16.973 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0938 | 0.2628 | 5.0139 | 0.0023 | 0.0013 | 15.623 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0937 | 0.2359 | 5.3671 | 0.0033 | 0.0031 | 14.823 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1171 | 0.3661 | 5.4789 | 0.003 | 0.003 | 14.467 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0976 | 0.2628 | 7.1493 | 0.0026 | 0.003 | 14.733 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | micro half split | 0.0636 | 0.9603 | 78.561 | 0.0003 | 0 | 6.3622 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0967 | 0.2356 | 5.6741 | 0.0004 | 0.0003 | 14.969 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0962 | 0.2337 | 5.5494 | 0.0028 | 0.0023 | 15.112 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1201 | 0.2819 | 5.3256 | 0.0031 | 0.0023 | 15.504 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1034 | 0.2686 | 5.0851 | 0.0063 | 0.0047 | 16.206 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1252 | 0.3347 | 5.3165 | 0.0038 | 0.0026 | 17.715 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.152 | 0.3404 | 6.9236 | 0.0087 | 0.0068 | 20.998 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2003 | 0.577 | 8.6548 | 0.0095 | 0.0067 | 25.377 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0763 | 0.452 | 2.3107 | 0.0037 | 0.0028 | 10.729 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1635 | 0.3607 | 1.9737 | 0.0107 | 0.0084 | 17.164 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2175 | 0.4317 | 1.9679 | 0.0233 | 0.0229 | 24.182 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2192 | 0.4699 | 2.4643 | 0.0866 | 0.0354 | 29.145 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3255 | 0.5944 | 3.4844 | 0.2622 | 0.0319 | 32.154 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3533 | 1.7543 | 16.012 | 0.0328 | 0.0239 | 15.576 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1951 | 1.5354 | 7.6212 | 0.0314 | 0.0248 | 15.499 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7845 | 1.0157 | 5.0468 | 0.0167 | 0.0131 | 15.945 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6322 | 0.8059 | 3.1544 | 0.0174 | 0.014 | 15.951 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.308 | 0.4022 | 1.8746 | 0.0058 | 0.0044 | 15.918 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1614 | 0.2074 | 2.3326 | 0.0029 | 0.0019 | 15.963 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0912 | 0.1352 | 1.4103 | 0.0072 | 0.0057 | 15.928 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1446 | 0.4244 | 2.4418 | 0.0187 | 0.0092 | 23.141 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1828 | 0.5443 | 2.2578 | 0.0249 | 0.0173 | 23.675 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1676 | 0.5693 | 2.938 | 0.0198 | 0.0145 | 23.875 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1801 | 0.4993 | 1.9301 | 0.0513 | 0.0366 | 24.192 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.174 | 0.6045 | 2.5919 | 0.0359 | 0.024 | 24.184 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.3956 | 1.2306 | 2.5322 | 0.0368 | 0.0272 | 30.438 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1429 | 0.7246 | 1.4048 | 0.0367 | 0.0349 | 30.919 |
