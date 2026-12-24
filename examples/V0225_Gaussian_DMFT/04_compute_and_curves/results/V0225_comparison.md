# V0225 macro and micro comparison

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
| All conditions | 104 | 0.3623 (102) | 0.49305 (102) | 3.2193 (102) | 0.20255 (102) | 0.1744 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.71205 (16) | 0.96965 (16) | 2.4485 (16) | 0.5086 (16) | 0.34955 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.67515 (20) | 0.9081 (20) | 2.8922 (20) | 0.2843 (20) | 0.24115 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.4839 (12) | 0.7573 (12) | 1.7141 (12) | 1.0869 (12) | 1.0387 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.1709 (14) | 0.2747 (14) | 5.7792 (14) | 0.054 (14) | 0.08995 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.19005 (14) | 0.29845 (14) | 5.2921 (14) | 0.10935 (14) | 0.1302 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.28935 (12) | 0.4142 (12) | 5.3994 (12) | 0.12865 (12) | 0.19195 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.4445 (14) | 0.78345 (14) | 2.0873 (14) | 0.20605 (14) | 0.15735 (14) |

## Paired measurements by condition

[Atlas](V0225_all_conditions_atlas.png) · [All observables and event times](V0225_grid_all_conditions_metrics.csv) · [Contrast panels](V0225_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1834 | 0.2588 | 6.2264 | 0.043 | 0.0861 | 43.867 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1867 | 0.273 | 6.0864 | 0.0673 | 0.0922 | 43.956 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1584 | 0.2398 | 3.4591 | 0.0226 | 0.0068 | 44.025 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1248 | 0.1939 | 2.5378 | 0.0403 | 0.0966 | 42.335 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3739 | 0.5247 | 1.3591 | 1.1854 | 0.8017 | 70.941 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7852 | 0.9714 | 2.5057 | 1.8297 | 1.5925 | 71.465 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7085 | 1.0156 | 1.3851 | 1.1767 | 1.0944 | 92.448 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.821 | 0.8934 | 1.0585 | 0.2252 | 0.085 | 98.285 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7156 | 0.9236 | 1.2209 | 0.1916 | 0.3089 | 194.96 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.074 | 1.5625 | 2.5141 | 0.8409 | 0.5474 | 195.28 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5799 | 0.9679 | 1.4485 | 1.9661 | 1.9106 | 193.32 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1759 | 1.4535 | 2.5305 | 0.5779 | 0.0267 | 185.41 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.66 | 0.9808 | 2.3912 | 0.4393 | 0.3902 | 174.88 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.0917 | 1.3751 | 2.0322 | 0.8257 | 0.793 | 175.28 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3106 | 2.2072 | 2.745 | 1.3484 | 1.3607 | 174.01 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8367 | 1.317 | 1.7062 | 0.0753 | 0.1328 | 168.97 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2914 | 0.309 | 5.4488 | 0.0885 | 0.1217 | 77.645 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4536 | 0.5371 | 1.7011 | 1.026 | 0.7077 | 86.499 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.6697 | 0.9022 | 3.0548 | 0.0883 | 0.0268 | 186.65 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.2065 | 1.6542 | 2.7296 | 0.2592 | 0.2932 | 182.41 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2984 | 0.3266 | 4.7553 | 0.0345 | 0.0502 | 74.325 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4656 | 0.5348 | 2.1402 | 1.1028 | 1.2497 | 92.845 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 2.141 | 2.586 | 2.4762 | 0.2855 | 0.3609 | 188.19 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.7437 | 2.4721 | 2.2029 | 0.2831 | 0.0798 | 178.58 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.17 | 0.2783 | 6.1694 | 0.1924 | 0.1742 | 32.853 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6806 | 0.914 | 1.3912 | 0.2611 | 0.2145 | 73.179 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5759 | 0.7673 | 1.6792 | 0.4364 | 0.2273 | 198.95 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6865 | 1.3097 | 1.43 | 0.0338 | 0.1854 | 169.58 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1575 | 0.2563 | 4.8461 | 0.0409 | 0.1141 | 32.912 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3811 | 0.5421 | 1.9677 | 0.3823 | 0.7499 | 78.926 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.28 | 2.4433 | 3.3838 | 0.5515 | 0.255 | 201.17 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.2803 | 2.2239 | 2.4125 | 0.1674 | 0.0837 | 169.68 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.386 | 0.6061 | 45.083 | 1.9075 | 2.6281 | 54.752 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 313 | 2 | 7 | micro half split | 2.5818 | 3.3931 | 12.928 | 12.519 | 13.191 | 83.105 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 974 | 4 | 20 | micro half split | 6.3404 | 7.1018 | 35.188 | 5.0652 | 5.5189 | 238 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 349 | 2 | 7 | micro half split | 3.7448 | 5.6045 | 13.954 | 1.1521 | 0.4693 | 186.88 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.366 | 0.5092 | 1.6883 | 1.7653 | 1.4222 | 72.956 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3376 | 0.4614 | 2.2375 | 0.7925 | 0.1542 | 73.413 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5684 | 0.9969 | 2.3575 | 1.0465 | 0.9951 | 93.636 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3217 | 0.4679 | 1.5921 | 2.1583 | 2.0508 | 100.16 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3644 | 0.7993 | 2.4044 | 0.6552 | 0.538 | 72.938 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5234 | 0.8106 | 1.7399 | 0.6931 | 1.1498 | 72.792 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5197 | 0.8998 | 2.1775 | 0.5221 | 0.4168 | 93.502 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.8939 | 0.9696 | 1.1018 | 1.1274 | 1.0822 | 100.63 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3899 | 0.6043 | 1.6326 | 0.5568 | 0.9487 | 78.705 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5709 | 0.7153 | 1.4962 | 1.6071 | 0.7647 | 78.178 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.0657 | 1.295 | 2.4532 | 2.357 | 1.5541 | 99.205 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4481 | 0.6652 | 1.6732 | 3.8247 | 3.3664 | 107.37 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2278 | 0.3375 | 7.5656 | 0.0134 | 0.045 | 33.108 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1612 | 0.2609 | 6.772 | 0.0118 | 0.0058 | 33.154 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1529 | 0.2353 | 6.1657 | 0.0384 | 0.0626 | 33.03 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1595 | 0.2631 | 5.818 | 0.076 | 0.1103 | 32.935 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1678 | 0.2753 | 5.7404 | 0.0689 | 0.1574 | 33.093 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2128 | 0.3997 | 5.6237 | 0.1387 | 0.1848 | 32.997 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1672 | 0.2691 | 4.8709 | 0.2188 | 0.3025 | 33.067 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1785 | 0.2907 | 4.918 | 0.1599 | 0.1444 | 33.064 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.2298 | 0.4436 | 10.849 | 0.484 | 0.5638 | 57.489 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.234 | 0.4769 | 9.5328 | 0.0228 | 0.0696 | 47.853 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.181 | 0.3089 | 6.548 | 0.0391 | 0.0486 | 38.394 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.174 | 0.2741 | 5.3966 | 0.1067 | 0.1154 | 30.97 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1579 | 0.2213 | 4.3329 | 0.0104 | 0.0096 | 21.757 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.1312 | 0.1878 | 4.3084 | 0.0017 | 0.0004 | 19.39 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.3056 | 0.3056 | 5.3365 | 0.1924 | 0.2116 | 86.674 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.2876 | 0.3358 | 5.2656 | 0.195 | 0.1605 | 65.739 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2439 | 0.3329 | 5.2741 | 0.2221 | 0.1515 | 44.131 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1505 | 0.2627 | 5.2878 | 0.0991 | 0.0945 | 28.197 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1971 | 0.3716 | 5.7482 | 0.0836 | 0.1353 | 21.176 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1356 | 0.2751 | 5.2965 | 0.1894 | 0.1472 | 20.588 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1321 | 0.3403 | 5.3249 | 0.1877 | 0.1572 | 20.936 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.235 | 0.308 | 5.1128 | 0.2503 | 0.1746 | 55.144 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.23 | 0.3241 | 5.1735 | 0.049 | 0.1036 | 49.223 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1667 | 0.226 | 5.1722 | 0.0603 | 0.0513 | 45.53 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.183 | 0.2645 | 5.1397 | 0.1065 | 0.1214 | 42.793 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1795 | 0.256 | 5.3468 | 0.0412 | 0.0486 | 40.452 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1713 | 0.2524 | 6.1928 | 0.0365 | 0.0408 | 38.707 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2006 | 0.2913 | 13.56 | 0.1122 | 0.1251 | 37.092 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1681 | 0.2311 | 6.8204 | 0.0013 | 0.0012 | 41.806 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2211 | 0.3231 | 6.3436 | 0.0108 | 0.0129 | 41.856 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.201 | 0.303 | 5.4447 | 0.0734 | 0.0952 | 42.403 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.187 | 0.2643 | 5.3541 | 0.0906 | 0.0961 | 43.88 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1926 | 0.2724 | 5.7358 | 0.1667 | 0.2173 | 49.761 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2691 | 0.3984 | 7.3337 | 0.0712 | 0.1666 | 66.426 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3096 | 0.43 | 8.3785 | 0.2101 | 0.3394 | 94.306 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.455 | 0.6782 | 1.5729 | 0.0667 | 0.072 | 69.748 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3277 | 0.474 | 1.6738 | 0.4446 | 0.4632 | 70.035 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5037 | 0.5989 | 2.6098 | 0.3976 | 0.6087 | 70.723 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3602 | 0.4715 | 1.9041 | 2.7679 | 3.9966 | 71.974 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.0401 | 1.1496 | 2.5179 | 1.8677 | 2.5457 | 102.32 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5644 | 1.7659 | 21.646 | 0.131 | 0.134 | 44.146 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.384 | 1.5562 | 10.133 | 0.0351 | 0.0127 | 43.328 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9162 | 1.0278 | 6.5892 | 0.0775 | 0.0836 | 44.326 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7155 | 0.7958 | 4.4928 | 0.0381 | 0.0786 | 44.076 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3646 | 0.4195 | 2.2082 | 0.0168 | 0.0078 | 43.788 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2063 | 0.2518 | 1.596 | 0.0275 | 0.0172 | 44.018 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1269 | 0.1738 | 2.2882 | 0.0465 | 0.0156 | 44.218 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.5144 | 0.8771 | 1.8189 | 0.4688 | 0.2304 | 70.342 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.3859 | 0.7711 | 2.0238 | 0.2811 | 0.383 | 72.04 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2918 | 0.5829 | 1.6409 | 0.8097 | 0.2567 | 71.531 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4526 | 0.5654 | 1.4676 | 1.2949 | 1.2529 | 72.309 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2846 | 0.4639 | 1.5677 | 0.596 | 0.1807 | 72.106 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.8866 | 1.3959 | 1.9272 | 0.5409 | 0.1935 | 194.36 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4364 | 1.0047 | 2.1508 | 1.5293 | 0.8315 | 198.06 |
