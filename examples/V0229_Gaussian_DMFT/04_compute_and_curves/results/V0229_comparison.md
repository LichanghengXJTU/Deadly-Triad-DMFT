# V0229 macro and micro comparison

Gaussian DMFT integrates observables over the predicted field law. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2.

Of 104 conditions, 102 have a paired checkpoint and 2 have none. The count with exactly one checkpoint is 5. Numerical failures affected 0 conditions.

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
| All conditions | 104 | 0.2392 (102) | 0.52205 (102) | 3.2033 (102) | 0.2112 (102) | 0.213 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.44325 (16) | 0.9951 (16) | 2.3445 (16) | 0.38605 (16) | 0.30805 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.26005 (20) | 1.084 (20) | 2.8941 (20) | 0.40465 (20) | 0.28365 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.3749 (12) | 0.77295 (12) | 1.7586 (12) | 0.7672 (12) | 0.97535 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.12325 (14) | 0.27815 (14) | 5.8209 (14) | 0.12185 (14) | 0.1462 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.1204 (14) | 0.31205 (14) | 5.3327 (14) | 0.0831 (14) | 0.1028 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.1671 (12) | 0.41425 (12) | 5.4253 (12) | 0.16165 (12) | 0.2359 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.3523 (14) | 0.78695 (14) | 2.0467 (14) | 0.169 (14) | 0.1933 (14) |

## Paired measurements by condition

[Atlas](V0229_all_conditions_atlas.png) · [All observables and event times](V0229_grid_all_conditions_metrics.csv) · [Contrast panels](V0229_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1172 | 0.2598 | 6.2606 | 0.054 | 0.0603 | 18.512 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1127 | 0.2745 | 6.1122 | 0.0326 | 0.0702 | 18.6 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0892 | 0.2409 | 3.4895 | 0.097 | 0.1034 | 17.71 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0666 | 0.1948 | 2.6182 | 0.0617 | 0.0731 | 14.129 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2786 | 0.5403 | 1.3974 | 0.4404 | 0.3123 | 51.169 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.672 | 1.0111 | 2.5535 | 0.293 | 0.1462 | 51.301 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5382 | 1.0214 | 1.4168 | 0.3386 | 0.9192 | 65.884 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7262 | 0.992 | 1.1982 | 1.13 | 0.9001 | 68.497 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3535 | 0.9154 | 1.2477 | 0.2074 | 0.3038 | 84.301 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5188 | 1.4732 | 2.3065 | 0.0356 | 0.0257 | 84.677 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2739 | 0.9202 | 1.3783 | 0.4335 | 0.3792 | 90.538 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7259 | 1.5486 | 2.6685 | 0.6643 | 0.148 | 82.986 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3677 | 0.9982 | 2.3826 | 0.764 | 0.7453 | 81.656 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6467 | 1.419 | 2.0989 | 0.6549 | 0.5013 | 81.642 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6506 | 2.1933 | 2.733 | 1.0646 | 0.8691 | 86.205 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5284 | 1.4528 | 1.9527 | 1.7824 | 1.1238 | 80.803 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1233 | 0.3094 | 5.451 | 0.1089 | 0.1399 | 18.353 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2533 | 0.5121 | 1.7021 | 1.1822 | 0.9892 | 51.63 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3302 | 0.919 | 3.1569 | 0.4614 | 0.2939 | 93.129 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.6369 | 1.6055 | 2.6313 | 0.0844 | 0.0614 | 93.233 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.117 | 0.327 | 4.7643 | 0.0992 | 0.1335 | 17.931 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2665 | 0.4803 | 2.0558 | 0.6685 | 1.0235 | 57.835 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.2602 | 2.5563 | 2.3964 | 0.5784 | 0.3434 | 92.163 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.7413 | 2.4713 | 2.1926 | 0.1166 | 0.045 | 90.592 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1204 | 0.2797 | 6.2111 | 0.1213 | 0.1519 | 18.852 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5479 | 0.9197 | 1.508 | 0.2062 | 0.0662 | 53.041 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2536 | 0.7151 | 1.8962 | 0.2726 | 0.157 | 84.203 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3551 | 1.2484 | 1.4471 | 0.624 | 0.4743 | 81.359 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1135 | 0.261 | 4.8938 | 0.086 | 0.1598 | 19.347 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2952 | 0.5209 | 1.8552 | 1.5737 | 1.2667 | 68.601 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7812 | 2.4121 | 3.2498 | 0.2905 | 0.2734 | 104.24 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.8199 | 2.2014 | 2.3381 | 0.3479 | 0.2136 | 97.667 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 84 | 1 | 2 | micro half split | 0.1905 | 1.5791 | 4.9361 | 2.3527 | 3.0268 | 24.13 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 110 | 1 | 3 | gaussian pole | 0.2393 | 2.2485 | 6.1254 | 11.28 | 13.007 | 30.597 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 93 | 1 | 2 | gaussian pole | 0.226 | 3.6561 | 6.2565 | 0.8516 | 1.1471 | 29.815 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 110 | 1 | 3 | gaussian pole | 0.1367 | 4.3507 | 17.62 | 1.4644 | 1.5404 | 17.513 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2917 | 0.5503 | 1.7085 | 1.4571 | 1.3037 | 54.058 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3227 | 0.5198 | 2.3064 | 0.7869 | 0.834 | 54.305 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3927 | 0.9675 | 2.4209 | 3.3908 | 2.1569 | 69.754 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2391 | 0.4721 | 1.546 | 0.7475 | 0.32 | 73.022 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2504 | 0.8035 | 2.5752 | 0.2202 | 0.4137 | 55.357 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4395 | 0.8543 | 1.7148 | 0.6062 | 1.1919 | 55.297 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3423 | 0.8512 | 2.1623 | 1.1332 | 1.2305 | 71.705 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.79 | 1.0245 | 1.1683 | 0.5309 | 0.2275 | 75.229 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3574 | 0.6498 | 1.5303 | 0.1849 | 0.3228 | 68.458 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5232 | 0.7424 | 1.5291 | 0.9152 | 1.5263 | 68.17 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.9657 | 1.3134 | 2.3918 | 0.4744 | 0.0878 | 87.117 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3924 | 0.701 | 1.8023 | 1.3188 | 1.1167 | 93.131 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1693 | 0.3413 | 7.6559 | 0.0791 | 0.0958 | 18.399 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1142 | 0.2637 | 6.8227 | 0.0024 | 0.0589 | 18.653 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1143 | 0.2378 | 6.169 | 0.0721 | 0.0863 | 18.894 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1125 | 0.2647 | 5.8545 | 0.2158 | 0.2037 | 18.97 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1199 | 0.2778 | 5.7873 | 0.2412 | 0.2562 | 18.994 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1318 | 0.4028 | 5.6671 | 0.1646 | 0.16 | 19.059 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1205 | 0.2717 | 4.8922 | 0.1937 | 0.2124 | 19.264 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1282 | 0.2938 | 4.9394 | 0.2322 | 0.2643 | 19.467 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1451 | 0.4572 | 11.164 | 0.525 | 0.5688 | 19.037 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1334 | 0.4845 | 9.5709 | 0.5533 | 0.6117 | 19.158 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.126 | 0.3136 | 6.591 | 0.0455 | 0.1324 | 19.56 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1265 | 0.2785 | 5.4825 | 0.0683 | 0.0331 | 18.381 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1076 | 0.2244 | 4.3841 | 0.023 | 0.0196 | 13.199 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.071 | 0.1888 | 4.3476 | 0.0089 | 0.0022 | 9.3699 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.1295 | 0.3075 | 5.35 | 0.0807 | 0.1049 | 18.825 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.1514 | 0.337 | 5.273 | 0.1161 | 0.123 | 18.861 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.166 | 0.3344 | 5.2919 | 0.2736 | 0.2494 | 18.843 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1121 | 0.2654 | 5.3154 | 0.0338 | 0.0588 | 18.916 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1635 | 0.3766 | 5.7902 | 0.0855 | 0.1357 | 19.043 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1203 | 0.2797 | 5.3657 | 0.1295 | 0.1007 | 19.266 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1205 | 0.3662 | 5.3968 | 0.1614 | 0.1786 | 19.677 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1517 | 0.3166 | 5.2244 | 0.1057 | 0.2172 | 20.75 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1297 | 0.3284 | 5.2412 | 0.0112 | 0.0171 | 19.154 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1064 | 0.2281 | 5.2216 | 0.0945 | 0.125 | 18.061 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1067 | 0.2656 | 5.1459 | 0.0604 | 0.0836 | 17.474 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1129 | 0.2577 | 5.4128 | 0.0217 | 0.0403 | 17.088 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1071 | 0.2663 | 7.6339 | 0.0052 | 0.0135 | 17.156 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 80 | 1 | 2 | micro half split | 0.0614 | 0.9274 | 57.141 | 0.0048 | 0.0007 | 6.8012 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1141 | 0.2331 | 6.8566 | 0.0009 | 0.0008 | 17.484 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1347 | 0.3239 | 6.3798 | 0.0156 | 0.0119 | 17.597 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1151 | 0.3052 | 5.4677 | 0.0089 | 0.0176 | 18.072 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1219 | 0.2671 | 5.383 | 0.1874 | 0.1749 | 18.8 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1233 | 0.274 | 5.7494 | 0.3551 | 0.2962 | 20.322 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1515 | 0.399 | 7.3663 | 0.0279 | 0.1756 | 23.366 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1827 | 0.4295 | 8.4459 | 0.137 | 0.3618 | 27.119 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.226 | 0.6826 | 1.582 | 0.0825 | 0.093 | 28.848 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2621 | 0.5076 | 1.6366 | 0.3949 | 0.4564 | 43.086 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4919 | 0.6867 | 2.7438 | 0.1863 | 0.5378 | 55.014 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.306 | 0.5232 | 1.7437 | 2.1038 | 2.2791 | 65.832 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8274 | 1.138 | 2.3687 | 5.9554 | 5.1153 | 71.423 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3479 | 1.7664 | 21.228 | 0.0449 | 0.0776 | 18.148 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1968 | 1.5562 | 9.9366 | 0.0412 | 0.0433 | 18.077 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7941 | 1.0283 | 6.4613 | 0.0846 | 0.0855 | 18.515 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6259 | 0.796 | 4.4309 | 0.029 | 0.0184 | 18.516 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3086 | 0.4208 | 2.2222 | 0.0799 | 0.1015 | 18.485 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1633 | 0.2521 | 1.6458 | 0.123 | 0.146 | 18.569 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0859 | 0.1774 | 2.2802 | 0.0063 | 0.0687 | 18.507 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.3985 | 0.894 | 1.8711 | 1.7542 | 1.5468 | 54.469 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2688 | 0.7779 | 1.8426 | 0.215 | 0.7322 | 56.055 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1797 | 0.5645 | 1.6491 | 5.0512 | 4.3069 | 55.535 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.396 | 0.5807 | 1.5696 | 1.7201 | 0.9839 | 56.228 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2976 | 0.5525 | 1.329 | 0.6649 | 0.636 | 56.02 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4793 | 1.4063 | 1.7888 | 0.6617 | 0.7118 | 103.54 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.3064 | 1.1181 | 2.6888 | 0.8173 | 0.2406 | 107.65 |
