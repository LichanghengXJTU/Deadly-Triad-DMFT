# V0244 macro and micro comparison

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
| All conditions | 104 | 0.1434 (102) | 0.4054 (102) | 3.5903 (102) | 0.0166 (102) | 0.0106 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.1552 (16) | 0.54555 (16) | 2.3106 (16) | 0.0214 (16) | 0.01655 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.18955 (20) | 0.675 (20) | 2.931 (20) | 0.0312 (20) | 0.02115 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.18725 (12) | 0.4903 (12) | 2.3669 (12) | 0.0414 (12) | 0.02845 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.10025 (14) | 0.28165 (14) | 6.0814 (14) | 0.0046 (14) | 0.0033 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.1086 (14) | 0.27385 (14) | 5.5677 (14) | 0.00315 (14) | 0.0029 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.13685 (12) | 0.34935 (12) | 5.7768 (12) | 0.0075 (12) | 0.0057 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.1824 (14) | 0.59555 (14) | 2.4509 (14) | 0.02375 (14) | 0.01685 (14) |

## Paired measurements by condition

[Atlas](V0244_all_conditions_atlas.png) · [All observables and event times](V0244_grid_all_conditions_metrics.csv) · [Contrast panels](V0244_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1144 | 0.2582 | 6.1826 | 0.0042 | 0.0036 | 15.762 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1232 | 0.3274 | 6.5405 | 0.0044 | 0.0029 | 15.804 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.102 | 0.2646 | 3.7692 | 0.0037 | 0.0023 | 15.004 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0639 | 0.2167 | 2.1933 | 0.0087 | 0.0049 | 12.049 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1228 | 0.4595 | 2.354 | 0.0199 | 0.0162 | 22.985 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1902 | 0.4996 | 2.1189 | 0.0116 | 0.0092 | 23.072 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1337 | 0.3561 | 2.6928 | 0.0166 | 0.0117 | 26.858 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1212 | 0.3926 | 2.2539 | 0.0229 | 0.0134 | 24.526 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2156 | 1.0009 | 2.6447 | 0.0764 | 0.0667 | 27.434 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1529 | 0.5969 | 2.1175 | 0.0402 | 0.0328 | 27.51 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2033 | 0.5915 | 1.6192 | 0.044 | 0.0407 | 28.639 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3394 | 0.8604 | 2.6452 | 0.1261 | 0.0981 | 24.691 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2071 | 0.7044 | 2.195 | 0.0361 | 0.022 | 27.521 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1928 | 0.7824 | 2.2672 | 0.0166 | 0.0176 | 27.515 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1657 | 1.2636 | 2.0528 | 0.054 | 0.0363 | 28.333 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1575 | 1.2794 | 3.4113 | 0.0455 | 0.0169 | 24.862 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0961 | 0.2304 | 5.7097 | 0.0056 | 0.0048 | 15.49 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1695 | 0.343 | 2.2151 | 0.0123 | 0.0083 | 23.514 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1434 | 0.554 | 2.0538 | 0.023 | 0.0196 | 27.981 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2012 | 0.607 | 1.9023 | 0.0826 | 0.0718 | 27.913 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0871 | 0.2318 | 5.4865 | 0.0086 | 0.0072 | 15.111 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1573 | 0.5177 | 1.9364 | 0.0385 | 0.0323 | 21.722 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1273 | 0.8536 | 2.0135 | 0.0453 | 0.0347 | 25.802 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2457 | 0.7226 | 2.5023 | 0.0176 | 0.0119 | 26.129 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0994 | 0.2562 | 6.3954 | 0.0025 | 0.0014 | 16.096 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1905 | 0.5303 | 2.4916 | 0.0326 | 0.0127 | 23.29 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.203 | 0.9949 | 3.0073 | 0.0382 | 0.0242 | 28.086 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3341 | 1.3871 | 2.3178 | 0.0519 | 0.0438 | 27.992 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0998 | 0.259 | 5.2119 | 0.0053 | 0.0036 | 16.468 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1427 | 0.6274 | 2.8548 | 0.0298 | 0.0107 | 24.907 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3121 | 2.362 | 3.993 | 0.0243 | 0.0227 | 29.772 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2079 | 1.7045 | 2.4895 | 0.0241 | 0.0177 | 30.094 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 486 | 2 | 10 | micro half split | 0.3356 | 1.1749 | 10.757 | 0.5174 | 0.314 | 23.4 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 454 | 2 | 10 | micro half split | 0.1886 | 1.5102 | 8.1965 | 3.411 | 2.8484 | 21.549 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 804 | 4 | 17 | micro half split | 0.9151 | 1.9562 | 11.442 | 6.2875 | 5.8459 | 48.639 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 437 | 2 | 9 | micro half split | 0.3939 | 2.971 | 7.0756 | 3.5443 | 2.9503 | 42.98 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1909 | 0.4765 | 2.4241 | 0.0305 | 0.0149 | 23.559 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1222 | 0.3612 | 2.5313 | 0.0439 | 0.0253 | 23.466 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2365 | 0.5041 | 2.273 | 0.022 | 0.0069 | 27.688 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1579 | 0.5396 | 1.88 | 0.0493 | 0.0498 | 25.415 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2291 | 0.4556 | 2.5871 | 0.0404 | 0.0274 | 23.984 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1832 | 0.3902 | 2.6227 | 0.0418 | 0.0275 | 23.835 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2008 | 0.5724 | 2.3526 | 0.041 | 0.0294 | 27.942 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.217 | 0.728 | 2.3812 | 0.0526 | 0.0373 | 25.71 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1434 | 0.3673 | 2.3099 | 0.0508 | 0.0447 | 24.629 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1893 | 0.5965 | 2.487 | 0.0233 | 0.0138 | 24.866 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1852 | 0.5251 | 1.8659 | 0.0353 | 0.0429 | 29.152 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1145 | 0.2066 | 1.4231 | 0.1115 | 0.0829 | 27.852 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.115 | 0.2892 | 7.8845 | 0.0026 | 0.0016 | 15.778 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1168 | 0.3035 | 7.0846 | 0.0031 | 0.002 | 16 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1088 | 0.2998 | 6.4885 | 0.0021 | 0.0011 | 16.136 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1081 | 0.2539 | 6.268 | 0.0078 | 0.0059 | 16.159 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1008 | 0.2815 | 5.8947 | 0.0057 | 0.0041 | 16.199 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0997 | 0.2584 | 5.7808 | 0.0089 | 0.0068 | 16.268 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1079 | 0.2456 | 5.4857 | 0.007 | 0.0056 | 16.346 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.123 | 0.2818 | 5.2235 | 0.0061 | 0.0049 | 16.41 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.0965 | 0.4089 | 9.9718 | 0.0135 | 0.0116 | 13.937 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.0841 | 0.3385 | 8.6609 | 0.0064 | 0.0054 | 11.398 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.091 | 0.3204 | 6.8917 | 0.0026 | 0.0019 | 14.473 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0977 | 0.2498 | 5.2277 | 0.0035 | 0.0025 | 15.607 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.0934 | 0.2262 | 4.6821 | 0.0024 | 0.0016 | 12.395 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0626 | 0.1807 | 4.4143 | 0.0016 | 0.0006 | 9.0543 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.1028 | 0.2467 | 5.5572 | 0.0032 | 0.0028 | 15.973 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.102 | 0.2467 | 5.7202 | 0.002 | 0.0008 | 16.018 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1146 | 0.2845 | 5.5781 | 0.008 | 0.0063 | 15.991 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1063 | 0.2662 | 5.7024 | 0.0038 | 0.0024 | 16.055 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1187 | 0.3127 | 5.5049 | 0.0048 | 0.0034 | 16.162 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1178 | 0.3137 | 5.6134 | 0.0031 | 0.0023 | 16.379 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1109 | 0.2815 | 5.6509 | 0.0029 | 0.0025 | 16.691 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1181 | 0.2999 | 5.2559 | 0.0067 | 0.0037 | 18.137 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1157 | 0.2502 | 5.3427 | 0.0116 | 0.0082 | 16.429 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.094 | 0.2631 | 5.4481 | 0.0022 | 0.0012 | 15.413 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0936 | 0.2359 | 5.4083 | 0.0033 | 0.0031 | 14.788 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1195 | 0.3688 | 5.5512 | 0.003 | 0.003 | 14.466 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.099 | 0.2643 | 6.5324 | 0.0026 | 0.003 | 14.626 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | micro half split | 0.0636 | 0.9603 | 78.561 | 0.0003 | 0 | 6.3622 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0946 | 0.2334 | 6.669 | 0.0004 | 0.0003 | 14.735 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0945 | 0.232 | 6.3957 | 0.0028 | 0.0023 | 14.876 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.117 | 0.2786 | 5.9277 | 0.003 | 0.0022 | 15.27 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1011 | 0.2661 | 5.6259 | 0.0063 | 0.0046 | 15.975 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1262 | 0.3358 | 6.0729 | 0.0038 | 0.0026 | 17.484 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1475 | 0.3359 | 8.0477 | 0.0087 | 0.0068 | 20.777 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1974 | 0.574 | 9.5921 | 0.0095 | 0.0068 | 25.175 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0758 | 0.4524 | 2.3294 | 0.0037 | 0.0028 | 10.737 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.164 | 0.3628 | 1.9981 | 0.0107 | 0.0084 | 17.214 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2157 | 0.4308 | 1.9285 | 0.0223 | 0.0223 | 24.214 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2027 | 0.4531 | 2.5328 | 0.0833 | 0.0351 | 29.303 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.288 | 0.5568 | 3.0425 | 0.2361 | 0.0575 | 32.197 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3556 | 1.7567 | 20.143 | 0.0328 | 0.0238 | 15.395 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1951 | 1.5353 | 9.5707 | 0.0314 | 0.0248 | 15.32 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7862 | 1.0174 | 6.2876 | 0.0167 | 0.0131 | 15.77 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.631 | 0.8046 | 3.9018 | 0.0174 | 0.014 | 15.777 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3077 | 0.4019 | 2.1822 | 0.0058 | 0.0044 | 15.744 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1609 | 0.2069 | 2.0421 | 0.0029 | 0.0019 | 15.792 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0902 | 0.1341 | 1.6812 | 0.0072 | 0.0057 | 15.755 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1443 | 0.4257 | 2.4225 | 0.0202 | 0.0105 | 23.155 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1727 | 0.5337 | 2.1037 | 0.0265 | 0.0184 | 23.652 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1761 | 0.5795 | 3.1038 | 0.021 | 0.0153 | 23.857 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1855 | 0.5067 | 1.9149 | 0.0517 | 0.0366 | 24.175 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1793 | 0.6116 | 2.6477 | 0.0364 | 0.0248 | 24.18 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4052 | 1.2452 | 2.4793 | 0.0382 | 0.0285 | 30.069 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1507 | 0.7355 | 1.3765 | 0.037 | 0.0348 | 30.55 |
