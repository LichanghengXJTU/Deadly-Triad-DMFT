# V0223 macro and micro comparison

NGQ-DMFT uses Q = 25600 particles. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2. Each particle carries its own state into the next batch. Trace norm averages the absolute trace. Dynamic M2 uses the first action of the next batch. Crossing one describes a single multiplier. A product over dependent steps requires its joint law.

Of 104 conditions, 100 have a paired checkpoint and 4 have none. The count with exactly one checkpoint is 44. Numerical failures affected 0 conditions.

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
| All conditions | 104 | 0.4109 (100) | 0.90875 (100) | 4.3421 (100) | 0.00765 (100) | 0.0039 (100) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.71875 (16) | 1.0369 (16) | 2.0149 (16) | 0.03475 (16) | 0.0304 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.50455 (20) | 1.2691 (20) | 3.9434 (20) | 0.00615 (20) | 0.00375 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.37675 (12) | 1.0059 (12) | 2.2397 (12) | 0.0019 (12) | 0 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.322 (14) | 0.877 (14) | 5.3308 (14) | 0.0024 (14) | 0.0003 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.27625 (12) | 0.6362 (12) | 5.8675 (12) | 0.0048 (12) | 0.0032 (12) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.513 (12) | 0.84345 (12) | 5.0661 (12) | 0.0061 (12) | 0.00275 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.37915 (14) | 1.269 (14) | 3.3668 (14) | 0.0108 (14) | 0.0038 (14) |

## Paired measurements by condition

[Atlas](V0223_all_conditions_atlas.png) · [All observables and event times](V0223_grid_all_conditions_metrics.csv) · [Contrast panels](V0223_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2345 | 0.3307 | 7.3792 | 0.009 | 0.0077 | 43.782 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2311 | 0.3231 | 18.477 | 0.0053 | 0.004 | 43.778 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.174 | 0.2608 | 3.9324 | 0.0066 | 0.0053 | 43.861 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 640 | 3 | 13 | macro half split | 0.2028 | 0.3153 | 46.847 | 0.0079 | 0.0055 | 42.066 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5157 | 0.6367 | 1.7584 | 0.0157 | 0.0061 | 77.282 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8725 | 1.1166 | 2.6145 | 0.0337 | 0.0259 | 78.122 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6425 | 0.9232 | 1.4358 | 0.0198 | 0.0126 | 95.873 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.0556 | 1.1461 | 2.0283 | 0.022 | 0.0158 | 102.07 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5834 | 0.8532 | 1.8948 | 0.0471 | 0.0374 | 195.86 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.2805 | 1.7962 | 1.7823 | 0.0691 | 0.058 | 196.24 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7261 | 1.0901 | 1.4673 | 0.1038 | 0.0849 | 194.17 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.0433 | 1.2193 | 1.587 | 0.1461 | 0.1256 | 186.79 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9068 | 1.1439 | 2.0015 | 0.0358 | 0.0349 | 176.1 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7114 | 0.9836 | 3.1362 | 0.0638 | 0.0461 | 176.57 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1904 | 2.1602 | 2.5774 | 0.0978 | 0.1006 | 176.08 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7287 | 1.1931 | 1.7436 | 0.1066 | 0.0997 | 169.22 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3724 | 0.3937 | 6.0967 | 0.0053 | 0.0038 | 78.067 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4923 | 0.5786 | 1.2683 | 0.0201 | 0.0135 | 114.34 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.9257 | 2.2326 | 3.7903 | 0.0207 | 0.0151 | 186.12 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.8051 | 1.2469 | 2.5574 | 0.0487 | 0.0431 | 183.08 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 390 | 2 | 8 | micro half split | 0.7563 | 0.8476 | 5.2578 | 0.006 | 0.0028 | 75.002 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.5642 | 0.6442 | 2.5191 | 0.0173 | 0.0119 | 103.06 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 2.1773 | 2.5459 | 2.7994 | 0.0453 | 0.0355 | 188.25 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.4174 | 2.282 | 11.048 | 0.0231 | 0.018 | 178.23 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2032 | 0.3068 | 10.121 | 0.0063 | 0.0037 | 32.616 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.68 | 0.9706 | 1.8501 | 0.0338 | 0.0289 | 78.028 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.8719 | 1.1192 | 2.8877 | 0.0688 | 0.0617 | 201.67 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.9013 | 1.7559 | 2.9596 | 0.0381 | 0.032 | 172.61 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3227 | 0.86 | 4.7891 | 0.0001 | 0 | 32.053 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.163 | 0.8811 | 2.3577 | 0 | 0 | 28.748 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.5168 | 6.8779 | 6.2389 | 0.0004 | 0 | 23.382 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2095 | 4.0177 | 3.0418 | 0.0006 | 0 | 15.968 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.4033 | 1.4357 | 4.8356 | 0 | 0 | 45.471 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.1674 | 1.2912 | 4.0965 | 0 | 0 | 31.275 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.2428 | 4.1123 | 6.7242 | 0.0002 | 0 | 26.57 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.1467 | 3.7611 | 6.9284 | 0.0002 | 0 | 17.89 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3771 | 0.5779 | 2.9078 | 0.0174 | 0.0101 | 79.519 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4929 | 0.6525 | 2.3432 | 0.0813 | 0.0665 | 78.853 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4383 | 0.6381 | 1.7772 | 0.0274 | 0.015 | 96.441 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6175 | 0.8169 | 1.5357 | 0.0839 | 0.0709 | 102.88 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3764 | 2.0776 | 2.6105 | 0.0018 | 0 | 28.54 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.329 | 1.7555 | 3.3131 | 0.0009 | 0 | 29.133 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.6653 | 3.3507 | 4.1845 | 0.002 | 0 | 35.832 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0936 | 0.4977 | 0.8791 | 0.0076 | 0 | 33.025 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2084 | 1.1383 | 2.0337 | 0.0001 | 0 | 28.551 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1621 | 0.8734 | 2.1362 | 0.0003 | 0 | 28.614 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.4703 | 2.4676 | 3.1107 | 0.0002 | 0 | 34.997 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2684 | 1.4096 | 1.2062 | 0.0001 | 0 | 33.087 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2662 | 0.3645 | 9.1143 | 0.0062 | 0.005 | 33.598 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1902 | 0.2864 | 8.0192 | 0.003 | 0.0014 | 33.093 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2067 | 0.3066 | 15.28 | 0.0179 | 0.0153 | 32.669 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 60 | 1 | 2 | macro half split | 0.4199 | 1.1186 | 4.9116 | 0.0018 | 0.0007 | 32.428 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 50 | 1 | 2 | micro half split | 0.4561 | 1.2076 | 5.6535 | 0.0113 | 0.0005 | 32.609 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 30 | 1 | 1 | macro half split | 0.5412 | 1.4255 | 4.9465 | 0.0012 | 0 | 32.511 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3119 | 0.829 | 5.1167 | 0 | 0 | 32.315 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3225 | 0.8598 | 5.2624 | 0.0002 | 0 | 32.176 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 48 | 1 | 1 | macro half split | 0.4878 | 1.3804 | 4.4789 | 0.0002 | 0 | 51.59 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.65 | 1.8047 | 5.3991 | 0.0055 | 0.0052 | 45.254 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 55 | 1 | 2 | theoretical horizon | 0.4059 | 1.1351 | 4.8047 | 0.0056 | 0.002 | 37.309 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.3215 | 0.8942 | 4.7053 | 0.0003 | 0.0001 | 30.696 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.2313 | 0.6388 | 5.5223 | 0.0036 | 0 | 22.123 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 50 | 1 | 1 | theoretical horizon | 0.2036 | 0.5607 | 5.5963 | 0.0016 | 0 | 16.671 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 810 | 4 | 17 | micro half split | 0.3686 | 0.3686 | 9.6034 | 0.0169 | 0.0113 | 86.104 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.2533 | 0.2917 | 26.447 | 0.0223 | 0.0165 | 65.273 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2821 | 0.3907 | 26.907 | 0.0221 | 0.0207 | 43.798 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 40 | 1 | 1 | theoretical horizon | 0.2883 | 0.8911 | 5.9726 | 0.0003 | 0 | 27.53 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 20 | 1 | 1 | theoretical horizon | 0.2704 | 1.1554 | 5.4902 | 0.0011 | 0 | 20.173 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 10 | 1 | 1 | theoretical horizon | 0.1539 | 0.8943 | 5.5048 | 0.0007 | 0 | 15.246 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.5697 | 0.9861 | 5.7141 | 0.0012 | 0 | 52.749 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 30 | 1 | 1 | theoretical horizon | 0.6709 | 1.2092 | 4.8542 | 0.0001 | 0 | 48.135 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2059 | 0.2695 | 9.079 | 0.0084 | 0.0064 | 45.629 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2254 | 0.3168 | 5.7625 | 0.0105 | 0.0101 | 43.282 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2292 | 0.3183 | 6.3685 | 0.0128 | 0.0125 | 41.311 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.4159 | 0.8817 | 5.145 | 0 | 0 | 39.757 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2061 | 0.2799 | 7.5627 | 0.0006 | 0.0004 | 43.691 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2266 | 0.3146 | 6.9127 | 0.0026 | 0.0016 | 43.505 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2122 | 0.3051 | 7.1956 | 0.0071 | 0.0057 | 43.474 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 130 | 1 | 3 | micro half split | 0.4491 | 0.8778 | 4.5089 | 0.0051 | 0.0025 | 43.73 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 50 | 1 | 2 | micro half split | 0.388 | 0.7594 | 5.0366 | 0.0241 | 0.0009 | 44.273 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 60 | 1 | 2 | micro half split | 0.4445 | 0.8675 | 5.0956 | 0.0023 | 0.0007 | 45.909 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 40 | 1 | 1 | micro half split | 0.5769 | 1.1224 | 5.4266 | 0.0025 | 0 | 49.888 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6898 | 1.1895 | 2.3904 | 0.0045 | 0.003 | 79.966 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5788 | 0.8194 | 1.4249 | 0.0205 | 0.0175 | 79.739 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8479 | 0.964 | 2.6236 | 0.0201 | 0.0145 | 78.981 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 650 | 3 | 14 | macro half split | 0.6237 | 0.7723 | 1.4469 | 0.0516 | 0.0347 | 79.395 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8085 | 0.8763 | 10.003 | 0.0995 | 0.0765 | 111.78 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.6119 | 1.8344 | 19.714 | 0.0434 | 0.0313 | 44.395 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.4298 | 1.6101 | 9.5491 | 0.0418 | 0.0329 | 43.296 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9394 | 1.0469 | 6.06 | 0.019 | 0.0143 | 44.25 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.745 | 0.8294 | 4.1571 | 0.011 | 0.0081 | 43.905 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3663 | 0.4167 | 2.1931 | 0.0077 | 0.0063 | 43.786 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.204 | 0.246 | 1.8751 | 0.0071 | 0.0053 | 43.879 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1249 | 0.1545 | 9.4451 | 0.0061 | 0.0036 | 44.087 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.5175 | 2.4032 | 3.1472 | 0.0106 | 0.0003 | 33.665 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.4674 | 2.1541 | 2.2029 | 0.0044 | 0.0002 | 34.104 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.3295 | 1.491 | 4.2052 | 0.0094 | 0.0002 | 34.529 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1599 | 0.7276 | 1.902 | 0.0165 | 0.0007 | 34.281 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.2115 | 0.9584 | 2.2326 | 0.006 | 0.0006 | 34.46 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.392 | 3.3733 | 3.5864 | 0.0373 | 0.0027 | 33.782 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.3604 | 3.0118 | 2.6742 | 0.0182 | 0.004 | 34.703 |
