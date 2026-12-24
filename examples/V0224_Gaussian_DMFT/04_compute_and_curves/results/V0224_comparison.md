# V0224 macro and micro comparison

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
| All conditions | 104 | 0.2357 (102) | 0.54795 (102) | 3.3449 (102) | 0.08145 (102) | 0.0529 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.3357 (16) | 0.894 (16) | 2.1306 (16) | 0.1604 (16) | 0.11125 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.3136 (20) | 1.242 (20) | 3.234 (20) | 0.09925 (20) | 0.0574 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.405 (12) | 0.7693 (12) | 1.9526 (12) | 0.5999 (12) | 0.3906 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.1265 (14) | 0.298 (14) | 5.8064 (14) | 0.01885 (14) | 0.0127 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.12605 (14) | 0.3182 (14) | 5.0927 (14) | 0.02935 (14) | 0.0213 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.1727 (12) | 0.41775 (12) | 5.2607 (12) | 0.07655 (12) | 0.04975 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.37425 (14) | 0.81835 (14) | 2.0122 (14) | 0.15805 (14) | 0.1216 (14) |

## Paired measurements by condition

[Atlas](V0224_all_conditions_atlas.png) · [All observables and event times](V0224_grid_all_conditions_metrics.csv) · [Contrast panels](V0224_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1242 | 0.2782 | 6.2469 | 0.0554 | 0.0399 | 18.939 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.117 | 0.2906 | 6.107 | 0.0483 | 0.0347 | 19.02 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0831 | 0.218 | 3.3431 | 0.0222 | 0.018 | 17.937 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0683 | 0.1767 | 2.6787 | 0.0399 | 0.0248 | 14.135 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3045 | 0.5289 | 1.699 | 0.2697 | 0.2092 | 64.193 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5839 | 0.9373 | 2.5974 | 0.1858 | 0.1339 | 64.845 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4142 | 0.8125 | 1.7335 | 0.5732 | 0.4062 | 79.597 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5945 | 0.8292 | 2.0217 | 0.9275 | 0.6561 | 82.903 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3204 | 0.8507 | 1.4693 | 0.2386 | 0.1548 | 85.284 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5911 | 1.7224 | 2.164 | 0.1795 | 0.1188 | 85.737 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.351 | 0.9697 | 1.7153 | 0.331 | 0.264 | 91.644 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5512 | 1.2805 | 2.6895 | 1.178 | 0.8473 | 83.54 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2818 | 0.9807 | 2.0972 | 0.0906 | 0.0523 | 71.454 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4565 | 1.3252 | 2.0036 | 0.1398 | 0.1037 | 71.67 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.532 | 2.0086 | 3.3466 | 0.1322 | 0.0852 | 78.362 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2464 | 1.1045 | 1.6284 | 0.1413 | 0.0724 | 71.326 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1289 | 0.3303 | 5.1717 | 0.0452 | 0.0355 | 18.987 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.252 | 0.6073 | 1.5171 | 0.0877 | 0.0598 | 67.709 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2989 | 0.9038 | 4.0716 | 0.0684 | 0.055 | 94.453 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.44 | 1.4635 | 3.2097 | 0.0142 | 0.0051 | 80.65 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.122 | 0.3427 | 4.3205 | 0.02 | 0.0152 | 18.645 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3738 | 0.6523 | 1.8118 | 0.1963 | 0.1524 | 66.277 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.2999 | 2.5473 | 2.7276 | 0.0549 | 0.0372 | 96.606 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.6379 | 2.5491 | 2.2754 | 0.0275 | 0.0214 | 80.099 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.124 | 0.279 | 6.1439 | 0.0086 | 0.0047 | 19.251 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5933 | 1.0206 | 2.2037 | 0.5806 | 0.4194 | 64.505 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3575 | 0.9146 | 1.9305 | 0.0705 | 0.0456 | 84.535 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3761 | 1.5381 | 2.2304 | 0.2198 | 0.1483 | 70.946 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1165 | 0.275 | 4.5107 | 0.1847 | 0.1183 | 19.928 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3283 | 0.5281 | 1.7004 | 0.1108 | 0.0675 | 70.233 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7095 | 2.2744 | 3.2584 | 0.2205 | 0.1412 | 105.96 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6343 | 1.8723 | 2.2881 | 0.0463 | 0.0208 | 86.703 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 126 | 1 | 3 | micro half split | 0.1873 | 1.5612 | 4.6251 | 2.9609 | 1.5972 | 23.544 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 138 | 1 | 3 | gaussian pole | 0.1311 | 2.4486 | 5.7041 | 6.2884 | 5.6205 | 16.697 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 152 | 1 | 4 | gaussian pole | 0.1146 | 4.7215 | 6.4908 | 1.9256 | 2.1658 | 13.911 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 45 | 1 | 1 | micro half split | 0.1048 | 6.5262 | 8.4939 | 0.1175 | 0 | 11.371 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2962 | 0.5611 | 1.3978 | 0.3517 | 0.2324 | 65.584 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2876 | 0.4975 | 2.2596 | 0.1086 | 0.0657 | 65.987 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4622 | 0.7577 | 1.6381 | 0.6045 | 0.4514 | 80.98 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3716 | 0.6848 | 1.5406 | 2.6578 | 1.914 | 84.822 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3067 | 0.7809 | 2.2311 | 0.0936 | 0.0605 | 67.145 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3965 | 0.7885 | 2.1053 | 0.4841 | 0.3281 | 66.804 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5467 | 1.0959 | 2.0571 | 0.5953 | 0.3857 | 82.888 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6899 | 0.9124 | 2.316 | 1.4184 | 1.0497 | 87.006 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4135 | 0.6617 | 1.8481 | 0.4849 | 0.3258 | 70.003 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7113 | 0.9273 | 1.4478 | 0.6089 | 0.3955 | 69.917 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.9969 | 1.488 | 2.8514 | 0.8154 | 0.5245 | 88.884 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3266 | 0.5348 | 1.5726 | 2.2405 | 1.488 | 93.064 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1693 | 0.3267 | 7.5498 | 0.0159 | 0.0104 | 18.64 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1184 | 0.2603 | 6.7217 | 0.0084 | 0.0054 | 18.971 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1154 | 0.2406 | 6.0831 | 0.0317 | 0.0225 | 19.279 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1192 | 0.2968 | 5.8769 | 0.0202 | 0.0132 | 19.376 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1231 | 0.2911 | 5.736 | 0.0227 | 0.014 | 19.431 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1383 | 0.4353 | 5.4524 | 0.0167 | 0.0106 | 19.543 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1259 | 0.2791 | 4.7442 | 0.0419 | 0.0288 | 19.802 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1328 | 0.3095 | 4.6484 | 0.0155 | 0.0093 | 20.042 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1468 | 0.4343 | 11.314 | 0.3801 | 0.2837 | 20.074 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.137 | 0.5046 | 9.435 | 0.038 | 0.0292 | 19.914 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1271 | 0.3168 | 6.3654 | 0.0175 | 0.0122 | 20.17 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1415 | 0.2992 | 5.0879 | 0.112 | 0.0797 | 18.933 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1021 | 0.222 | 4.1525 | 0.0036 | 0.0014 | 13.67 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0749 | 0.1922 | 4.0231 | 0.002 | 0.0007 | 9.6931 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.1324 | 0.3159 | 4.9027 | 0.0118 | 0.0074 | 19.483 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.156 | 0.3459 | 4.987 | 0.0086 | 0.0057 | 19.455 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1655 | 0.3658 | 5.0778 | 0.0125 | 0.0082 | 19.383 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1172 | 0.2676 | 5.198 | 0.0946 | 0.0668 | 19.383 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1531 | 0.3534 | 5.4492 | 0.0444 | 0.0285 | 19.432 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1273 | 0.292 | 5.2413 | 0.04 | 0.0276 | 19.521 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1203 | 0.3384 | 5.4186 | 0.013 | 0.01 | 19.713 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1516 | 0.3205 | 5.0607 | 0.0413 | 0.0227 | 21.227 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1362 | 0.3372 | 5.0436 | 0.0645 | 0.04 | 19.67 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1119 | 0.233 | 4.9297 | 0.0411 | 0.0296 | 18.615 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1089 | 0.2552 | 4.8349 | 0.0368 | 0.0312 | 18.074 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1248 | 0.2847 | 5.1076 | 0.0219 | 0.0199 | 17.666 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1097 | 0.2771 | 6.9338 | 0.0073 | 0.0078 | 17.748 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 80 | 1 | 2 | micro half split | 0.0643 | 0.954 | 51.736 | 0.0007 | 0.0002 | 7.0254 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1191 | 0.2417 | 6.4432 | 0.0005 | 0.0003 | 18.071 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1355 | 0.3042 | 5.8684 | 0.0034 | 0.0026 | 18.179 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1168 | 0.2956 | 5.3254 | 0.038 | 0.0277 | 18.626 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1244 | 0.2573 | 5.1959 | 0.0044 | 0.0032 | 19.316 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.128 | 0.2779 | 5.6746 | 0.0614 | 0.0407 | 20.82 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1564 | 0.4003 | 7.2912 | 0.1234 | 0.0588 | 23.797 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.189 | 0.4352 | 8.4509 | 0.2229 | 0.0755 | 27.588 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3692 | 1.0533 | 2.0196 | 0.0171 | 0.0136 | 39.646 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3716 | 0.654 | 1.28 | 0.0917 | 0.0675 | 53.965 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4661 | 0.6894 | 1.7905 | 0.4913 | 0.3294 | 68.568 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4517 | 0.6539 | 1.5344 | 1.0073 | 0.6794 | 73.315 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6056 | 0.8126 | 2.9164 | 3.4801 | 2.6398 | 74.655 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3741 | 1.8247 | 19.916 | 0.0363 | 0.0258 | 18.645 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.2324 | 1.6087 | 9.6087 | 0.0243 | 0.0194 | 18.589 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8206 | 1.0642 | 6.108 | 0.0029 | 0.0015 | 18.947 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6452 | 0.8285 | 4.3405 | 0.0162 | 0.0101 | 18.925 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3139 | 0.432 | 2.201 | 0.0163 | 0.0124 | 18.918 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1642 | 0.2622 | 1.4814 | 0.0185 | 0.0136 | 19.022 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0885 | 0.1706 | 2.3369 | 0.0752 | 0.0535 | 18.949 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.3982 | 0.8457 | 1.6181 | 4.2827 | 3.1362 | 66.328 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.3503 | 0.8082 | 1.8232 | 3.7955 | 2.8187 | 67.41 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.225 | 0.475 | 1.8233 | 0.2409 | 0.1897 | 67.033 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.495 | 0.6797 | 1.3423 | 2.9395 | 2.083 | 68.373 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1793 | 0.3962 | 1.4163 | 0.5514 | 0.3971 | 68.021 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.5191 | 1.419 | 2.207 | 1.5542 | 1.0869 | 103.93 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.3346 | 1.1506 | 1.1997 | 2.8148 | 1.993 | 107.44 |
