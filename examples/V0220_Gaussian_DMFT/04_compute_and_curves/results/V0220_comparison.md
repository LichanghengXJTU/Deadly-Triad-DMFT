# V0220 macro and micro comparison

Gaussian DMFT integrates observables over the predicted field law. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2.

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
| All conditions | 104 | 0.37605 (102) | 0.5308 (102) | 3.3004 (102) | 0.0691 (102) | 0.042 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.58685 (16) | 0.8722 (16) | 2.1336 (16) | 0.14265 (16) | 0.10555 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.7117 (20) | 0.9592 (20) | 3.204 (20) | 0.0988 (20) | 0.06335 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.46725 (12) | 0.7573 (12) | 1.9958 (12) | 0.54335 (12) | 0.35525 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.1792 (14) | 0.2952 (14) | 5.759 (14) | 0.0192 (14) | 0.01245 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.1924 (14) | 0.3105 (14) | 5.0515 (14) | 0.03845 (14) | 0.0255 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.29545 (12) | 0.4175 (12) | 5.2384 (12) | 0.07555 (12) | 0.05015 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.47055 (14) | 0.8132 (14) | 2.0339 (14) | 0.1632 (14) | 0.12415 (14) |

## Paired measurements by condition

[Atlas](V0220_all_conditions_atlas.png) · [All observables and event times](V0220_grid_all_conditions_metrics.csv) · [Contrast panels](V0220_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1964 | 0.2769 | 6.2129 | 0.0562 | 0.0406 | 45.563 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1975 | 0.2892 | 6.0792 | 0.0492 | 0.0355 | 45.499 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.146 | 0.217 | 3.3047 | 0.0219 | 0.0177 | 45.529 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1198 | 0.1761 | 2.6455 | 0.0396 | 0.0247 | 43.743 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3535 | 0.4867 | 1.6527 | 0.2623 | 0.2003 | 77.457 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.703 | 0.9378 | 2.5563 | 0.1549 | 0.1143 | 78.305 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5528 | 0.8248 | 1.7768 | 0.5946 | 0.4167 | 96.071 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.71 | 0.8138 | 2.074 | 0.8376 | 0.6001 | 102.2 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6349 | 0.8356 | 1.3959 | 0.2262 | 0.1481 | 195.54 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.0717 | 1.6989 | 2.1559 | 0.1706 | 0.1133 | 195.64 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5877 | 0.9532 | 1.6143 | 0.3068 | 0.2385 | 193.75 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.0349 | 1.278 | 2.6206 | 1.0788 | 0.7802 | 185.93 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.586 | 0.9088 | 1.9777 | 0.0686 | 0.0378 | 175.46 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9646 | 1.301 | 2.1113 | 0.1304 | 0.0978 | 176.06 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1822 | 1.9753 | 3.2962 | 0.104 | 0.0673 | 175.89 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4434 | 0.9158 | 1.5392 | 0.0911 | 0.0418 | 169.06 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3112 | 0.3297 | 5.1645 | 0.0448 | 0.0351 | 80.882 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.5117 | 0.6034 | 1.5825 | 0.0928 | 0.0632 | 117.56 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.644 | 0.892 | 3.9757 | 0.0604 | 0.0479 | 186.13 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.9186 | 1.4542 | 3.1657 | 0.0123 | 0.0054 | 182.71 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3138 | 0.3426 | 4.318 | 0.0197 | 0.0149 | 77.503 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.5657 | 0.6508 | 1.8152 | 0.1945 | 0.1512 | 105.6 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 2.1071 | 2.553 | 2.7243 | 0.0555 | 0.0381 | 188.55 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.6972 | 2.5306 | 2.2438 | 0.0276 | 0.0215 | 179.1 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1737 | 0.2777 | 6.092 | 0.0088 | 0.0049 | 34.054 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7082 | 1.0232 | 2.1964 | 0.5524 | 0.3958 | 78.115 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7152 | 0.8952 | 1.7711 | 0.0625 | 0.0418 | 200 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7724 | 1.615 | 2.0827 | 0.1818 | 0.1245 | 170.52 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1648 | 0.2707 | 4.447 | 0.1815 | 0.1163 | 33.981 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3792 | 0.5315 | 1.6993 | 0.1048 | 0.0635 | 80.222 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.0746 | 2.2505 | 3.2423 | 0.2157 | 0.1386 | 201.95 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.0763 | 1.8167 | 2.1557 | 0.0586 | 0.0279 | 170.52 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.5309 | 0.7487 | 55.852 | 3.6555 | 2.1719 | 53.342 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 464 | 2 | 10 | micro half split | 3.6681 | 4.6044 | 10.532 | 6.9463 | 6.5648 | 81.523 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 9.5417 | 10.352 | 16.899 | 7.0544 | 6.7814 | 191.64 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 8.8345 | 9.9249 | 13.843 | 5.1143 | 4.6634 | 181.12 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3532 | 0.5301 | 1.4924 | 0.3017 | 0.202 | 78.356 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3357 | 0.486 | 2.2334 | 0.0696 | 0.0422 | 78.798 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5338 | 0.7483 | 1.6788 | 0.5756 | 0.4255 | 96.419 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4431 | 0.6708 | 1.5641 | 2.5665 | 1.8508 | 102.53 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3942 | 0.7741 | 2.107 | 0.0625 | 0.041 | 79.156 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4706 | 0.7663 | 2.0965 | 0.4799 | 0.3231 | 78.775 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6465 | 1.0788 | 2.0747 | 0.5111 | 0.3269 | 97.028 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7724 | 0.8808 | 2.3435 | 1.4148 | 1.0523 | 104 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4639 | 0.6546 | 1.9168 | 0.4684 | 0.3158 | 79.877 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7715 | 0.9173 | 1.4482 | 0.5882 | 0.3836 | 79.63 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.1158 | 1.4878 | 2.8886 | 0.7902 | 0.5092 | 100.5 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3788 | 0.542 | 1.5508 | 2.1957 | 1.457 | 105.9 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2235 | 0.3217 | 7.4503 | 0.0169 | 0.0112 | 34.221 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1637 | 0.2569 | 6.6536 | 0.0087 | 0.0056 | 34.199 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1555 | 0.2382 | 6.0529 | 0.0321 | 0.0229 | 34.094 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1751 | 0.2953 | 5.8336 | 0.0206 | 0.0136 | 33.962 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1753 | 0.2887 | 5.6843 | 0.0221 | 0.0134 | 34.243 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2305 | 0.4328 | 5.4251 | 0.0178 | 0.0115 | 34.262 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.174 | 0.2764 | 4.719 | 0.0406 | 0.0281 | 34.191 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1874 | 0.3064 | 4.6108 | 0.0147 | 0.0088 | 34.126 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.2222 | 0.4176 | 11.112 | 0.3325 | 0.2469 | 57.942 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.2447 | 0.4975 | 9.3964 | 0.03 | 0.0221 | 49.131 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1831 | 0.3117 | 6.3075 | 0.0148 | 0.01 | 39.566 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1923 | 0.2951 | 5.0215 | 0.1102 | 0.0784 | 32.177 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1535 | 0.2197 | 4.0958 | 0.0036 | 0.0015 | 22.767 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.1366 | 0.1912 | 3.9813 | 0.002 | 0.0007 | 19.83 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.3139 | 0.3139 | 4.8911 | 0.0116 | 0.0071 | 90.065 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.2971 | 0.3452 | 4.9788 | 0.0087 | 0.0059 | 68.358 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2588 | 0.3646 | 5.0549 | 0.012 | 0.0079 | 45.913 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1566 | 0.2656 | 5.1703 | 0.0933 | 0.0658 | 28.923 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1854 | 0.3488 | 5.3892 | 0.0473 | 0.031 | 21.243 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1444 | 0.2886 | 5.1652 | 0.0401 | 0.0278 | 20.831 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.131 | 0.3116 | 5.3244 | 0.0137 | 0.0104 | 20.937 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.238 | 0.3119 | 4.9039 | 0.0416 | 0.0232 | 57.145 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2385 | 0.3324 | 4.9653 | 0.0596 | 0.0369 | 51.054 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.173 | 0.231 | 4.896 | 0.0419 | 0.0304 | 47.534 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1804 | 0.2541 | 4.8289 | 0.0368 | 0.0312 | 44.607 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1994 | 0.283 | 5.0482 | 0.0212 | 0.0192 | 42.287 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1789 | 0.2643 | 5.8019 | 0.0068 | 0.0073 | 40.427 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.216 | 0.3094 | 20.138 | 0.0829 | 0.0728 | 38.79 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1758 | 0.2397 | 6.4081 | 0.0005 | 0.0004 | 43.694 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2138 | 0.3033 | 5.8388 | 0.0034 | 0.0026 | 43.581 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1991 | 0.2936 | 5.3066 | 0.0379 | 0.0277 | 44.15 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1853 | 0.2545 | 5.1702 | 0.0052 | 0.0036 | 45.773 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1985 | 0.2767 | 5.6611 | 0.06 | 0.0396 | 51.182 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2741 | 0.3998 | 7.2652 | 0.1257 | 0.0607 | 67.358 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3168 | 0.4352 | 8.3872 | 0.218 | 0.0734 | 94.683 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5661 | 1.0531 | 2.0143 | 0.0172 | 0.0136 | 80.008 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4541 | 0.6442 | 1.2738 | 0.0911 | 0.0673 | 79.573 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5329 | 0.6754 | 1.7921 | 0.4572 | 0.3085 | 79.016 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.546 | 0.6455 | 1.9077 | 1.0997 | 0.7483 | 81.599 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7303 | 0.7988 | 2.3638 | 2.9433 | 2.2141 | 114.79 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.6082 | 1.8245 | 20.243 | 0.0363 | 0.0259 | 46.157 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.4295 | 1.6088 | 9.7635 | 0.024 | 0.0191 | 45.077 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9488 | 1.0638 | 6.2026 | 0.0028 | 0.0015 | 45.929 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.742 | 0.8282 | 4.4156 | 0.0157 | 0.0097 | 45.65 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3733 | 0.4308 | 2.2119 | 0.0168 | 0.0128 | 45.516 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2117 | 0.262 | 1.4374 | 0.0185 | 0.0136 | 45.626 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1256 | 0.1666 | 2.3582 | 0.0756 | 0.0538 | 45.823 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.5001 | 0.8458 | 1.6659 | 4.2428 | 3.1089 | 77.405 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.441 | 0.7982 | 1.954 | 3.7425 | 2.7794 | 78.471 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2724 | 0.4612 | 1.8245 | 0.2508 | 0.1945 | 78.042 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.5463 | 0.6649 | 1.3613 | 2.872 | 2.0366 | 79.508 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2286 | 0.3891 | 1.4986 | 0.5634 | 0.4043 | 79.204 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.9263 | 1.4304 | 2.1138 | 1.439 | 1.0059 | 195.17 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4268 | 1.0248 | 1.429 | 2.6684 | 1.8889 | 198.88 |
