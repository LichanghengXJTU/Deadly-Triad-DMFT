# V0233 macro and micro comparison

NGQ-DMFT uses Q = 25600 particles. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2. Each particle carries its own state into the next batch. Trace norm averages the absolute trace. Dynamic M2 uses the first action of the next batch. Crossing one describes a single multiplier. A product over dependent steps requires its joint law.

Of 104 conditions, 100 have a paired checkpoint and 4 have none. The count with exactly one checkpoint is 48. Numerical failures affected 0 conditions.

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
| All conditions | 104 | 0.2279 (100) | 1.3694 (100) | 6.1214 (100) | 0.0082 (100) | 0.00395 (100) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.61065 (16) | 1.0514 (16) | 2.5065 (16) | 0.03525 (16) | 0.02985 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.2275 (20) | 1.7066 (20) | 6.0691 (20) | 0.00945 (20) | 0.00645 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.13725 (12) | 2.1303 (12) | 6.8616 (12) | 0.0019 (12) | 0 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.1273 (14) | 1.1694 (14) | 8.1348 (14) | 0.00245 (14) | 5e-05 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.1942 (12) | 1.265 (12) | 8.8599 (12) | 0.00375 (12) | 0.00185 (12) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.377 (12) | 0.97495 (12) | 5.8904 (12) | 0.00595 (12) | 0.00125 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.15155 (14) | 1.5364 (14) | 4.9705 (14) | 0.00925 (14) | 0.0051 (14) |

## Paired measurements by condition

[Atlas](V0233_all_conditions_atlas.png) · [All observables and event times](V0233_grid_all_conditions_metrics.csv) · [Contrast panels](V0233_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1955 | 0.3783 | 6.1568 | 0.0087 | 0.0074 | 26.88 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2029 | 0.3654 | 5.6822 | 0.0046 | 0.0033 | 27.083 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1734 | 0.3742 | 4.5735 | 0.0082 | 0.0066 | 26.283 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 160 | 1 | 4 | macro half split | 0.1587 | 0.6723 | 3.7486 | 0.0079 | 0.007 | 23.365 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3912 | 0.548 | 2.0423 | 0.0131 | 0.0054 | 71.288 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8229 | 1.0676 | 3.3518 | 0.0285 | 0.0223 | 71.718 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6772 | 1.1628 | 2.4949 | 0.0186 | 0.01 | 92.927 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8834 | 1.1019 | 2.5181 | 0.0285 | 0.0246 | 98.362 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5441 | 0.9388 | 2.6545 | 0.0458 | 0.0369 | 202.18 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5491 | 2.1731 | 1.9972 | 0.0443 | 0.0375 | 202.99 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7773 | 1.0351 | 1.9419 | 0.1113 | 0.0895 | 200.28 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1972 | 1.5251 | 1.8388 | 0.1688 | 0.1492 | 192.57 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8478 | 1.1254 | 2.3252 | 0.042 | 0.04 | 181.94 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.532 | 0.919 | 2.4025 | 0.0498 | 0.0351 | 182.49 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.2288 | 2.4981 | 3.5474 | 0.0778 | 0.0821 | 181.32 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 400 | 2 | 9 | micro half split | 0.2784 | 1.1012 | 1.6663 | 0.1165 | 0.0746 | 175.84 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2521 | 0.4065 | 4.9212 | 0.0073 | 0.0061 | 36.925 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4522 | 0.6207 | 1.8906 | 0.0246 | 0.0171 | 65.927 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.5178 | 2.0676 | 3.0128 | 0.0144 | 0.008 | 193.71 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.812 | 1.4123 | 3.9539 | 0.0373 | 0.0332 | 191.73 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.7306 | 1.0191 | 9.3672 | 0.0191 | 0.0219 | 52.693 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 220 | 1 | 5 | macro half split | 0.0227 | 1.2888 | 4.9283 | 0.0024 | 0.0004 | 2.2927 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 440 | 2 | 9 | macro half split | 1.9896 | 3.6728 | 4.1698 | 0.0163 | 0.0068 | 225.02 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 650 | 3 | 14 | micro half split | 2.3111 | 4.3864 | 6.9744 | 0.018 | 0.014 | 215 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2029 | 0.3938 | 6.7196 | 0.0116 | 0.0082 | 32.345 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6108 | 1.0578 | 10.681 | 0.0281 | 0.0244 | 77.327 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.4614 | 1.813 | 5.0589 | 0.0447 | 0.0413 | 213.27 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.9598 | 1.7211 | 3.1728 | 0.0286 | 0.0202 | 184.02 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0165 | 1.5453 | 7.1921 | 0.0001 | 0 | 1.3478 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 30 | 1 | 1 | micro half split | 0.0077 | 1.4626 | 5.86 | 0 | 0 | 1.0216 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 30 | 1 | 1 | micro half split | 0.0266 | 7.3311 | 8.9462 | 0.0004 | 0 | 1.4041 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.006 | 2.4823 | 6.2782 | 0.0006 | 0 | 0.92105 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.0025 | 1.6921 | 5.5605 | 0 | 0 | 0.29035 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 20 | 1 | 1 | macro half split | 0.0019 | 2.1604 | 7.9887 | 0 | 0 | 0.24805 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 14 | 1 | 1 | micro half split | 0.0034 | 4.3078 | 9.4964 | 0.0002 | 0 | 0.43468 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.002 | 5.0601 | 15.876 | 0.0002 | 0 | 0.22376 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4938 | 0.7475 | 5.3091 | 0.0139 | 0.0145 | 84.449 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6963 | 1.0462 | 3.2414 | 0.0568 | 0.0464 | 81.81 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 70 | 1 | 2 | micro half split | 0.2338 | 3.2287 | 8.0686 | 0.013 | 0.0007 | 15.044 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5101 | 0.7918 | 3.5918 | 0.0641 | 0.0524 | 106.83 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.17 | 3.2886 | 10.283 | 0.0018 | 0 | 9.5127 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.123 | 2.2462 | 8.4994 | 0.0009 | 0 | 10.118 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1515 | 2.663 | 3.3974 | 0.002 | 0 | 11.739 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0801 | 1.4675 | 4.4143 | 0.0075 | 0 | 11.272 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0125 | 2.3999 | 8.3814 | 0.0001 | 0 | 0.97852 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 30 | 1 | 1 | macro half split | 0.0114 | 2.1405 | 29.28 | 0.0003 | 0 | 1.1022 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0116 | 2.12 | 9.4698 | 0.0002 | 0 | 1.1924 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0073 | 1.352 | 5.6546 | 0.0001 | 0 | 1.1205 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2722 | 0.4104 | 9.4795 | 0.0058 | 0.0047 | 29.189 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1945 | 0.3707 | 7.9549 | 0.0033 | 0.002 | 26.02 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2804 | 0.4613 | 14.552 | 0.0204 | 0.0177 | 33.393 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2309 | 0.438 | 24.221 | 0.0287 | 0.0238 | 40.245 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2861 | 0.5546 | 9.9549 | 0.0245 | 0.0191 | 42.89 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 30 | 1 | 1 | macro half split | 0.1168 | 1.2445 | 7.2336 | 0.0012 | 0 | 11.352 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0711 | 1.3868 | 7.0662 | 0 | 0 | 6.3524 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0156 | 1.4449 | 8.3147 | 0.0002 | 0 | 1.3673 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 40 | 1 | 1 | macro half split | 0.0262 | 1.7461 | 5.2062 | 0.0002 | 0 | 2.467 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 38 | 1 | 1 | macro half split | 0.0551 | 2.4521 | 7.9216 | 0.0005 | 0 | 3.1887 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 55 | 1 | 2 | theoretical horizon | 0.0635 | 1.4761 | 6.928 | 0.0094 | 0.0021 | 5.3792 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0806 | 1.0942 | 6.3437 | 0.0003 | 0.0001 | 8.3285 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1378 | 0.9517 | 8.8367 | 0.0035 | 0 | 15.942 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 50 | 1 | 1 | theoretical horizon | 0.3542 | 1.6696 | 13.502 | 0.0016 | 0 | 26.24 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 760 | 4 | 16 | micro half split | 0.5088 | 0.5088 | 7.3654 | 0.0305 | 0.0244 | 100.44 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 190 | 1 | 4 | macro half split | 0.2249 | 1.0076 | 5.9905 | 0.0113 | 0.0037 | 22.586 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 150 | 1 | 4 | macro half split | 0.1575 | 1.3915 | 7.3914 | 0.0063 | 0.0055 | 12.096 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 40 | 1 | 1 | theoretical horizon | 0.0816 | 1.2481 | 9.4869 | 0.0003 | 0 | 8.0542 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 20 | 1 | 1 | theoretical horizon | 0.1097 | 2.3511 | 13.787 | 0.0011 | 0 | 7.0462 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 10 | 1 | 1 | theoretical horizon | 0.0646 | 1.9125 | 37.882 | 0.0007 | 0 | 8.6337 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.2773 | 1.6769 | 15.968 | 0.0012 | 0 | 31.379 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 30 | 1 | 1 | theoretical horizon | 0.2135 | 1.3894 | 7.6421 | 0.0001 | 0 | 19.546 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.3302 | 0.4856 | 8.2329 | 0.0082 | 0.0059 | 40.269 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1749 | 0.3693 | 6.2319 | 0.0095 | 0.0092 | 22.618 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.3332 | 0.4901 | 9.8821 | 0.01 | 0.0097 | 32.616 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.1587 | 1.2819 | 27.442 | 0 | 0 | 14.31 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2348 | 0.3806 | 3.7223 | 0.0004 | 0.0002 | 38.325 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.273 | 0.518 | 3.8611 | 0.0029 | 0.0019 | 38.784 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 140 | 1 | 3 | macro half split | 0.1942 | 1.4016 | 5.9697 | 0.0077 | 0.0006 | 14.222 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 250 | 2 | 6 | micro half split | 0.5837 | 1.0597 | 26.817 | 0.0143 | 0.0098 | 50.665 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 40 | 1 | 1 | micro half split | 0.1968 | 1.4118 | 6.5577 | 0.0016 | 0 | 16.452 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 50 | 1 | 2 | macro half split | 0.3039 | 2.0894 | 8.8302 | 0.0029 | 0.0006 | 21.848 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 40 | 1 | 1 | macro half split | 0.3397 | 2.1583 | 5.8717 | 0.0025 | 0 | 31.201 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6482 | 0.8581 | 3.5345 | 0.0042 | 0.0028 | 84.051 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5947 | 0.803 | 4.5866 | 0.0115 | 0.0099 | 84.807 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5672 | 0.777 | 3.5554 | 0.0201 | 0.0105 | 83.147 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 510 | 3 | 11 | macro half split | 0.6134 | 0.8902 | 13.201 | 0.0524 | 0.0263 | 85.179 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 50 | 1 | 2 | macro half split | 0.4143 | 2.0052 | 5.9092 | 0.0168 | 0.0002 | 33.329 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.4866 | 1.8866 | 7.8536 | 0.0436 | 0.0316 | 26.476 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.2945 | 1.566 | 4.0807 | 0.0426 | 0.0334 | 26.538 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8542 | 1.0093 | 3.009 | 0.022 | 0.0167 | 26.989 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6888 | 0.8146 | 2.3238 | 0.0096 | 0.007 | 26.797 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3416 | 0.4453 | 1.8106 | 0.0082 | 0.0068 | 26.771 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2053 | 0.3432 | 2.0519 | 0.0083 | 0.0063 | 26.817 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1479 | 0.2784 | 1.9422 | 0.008 | 0.006 | 26.96 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 20 | 1 | 1 | macro half split | 0.0986 | 2.4043 | 11.401 | 0.0003 | 0 | 7.4948 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 40 | 1 | 1 | macro half split | 0.0958 | 2.2836 | 5.193 | 0.0012 | 0 | 7.3863 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0927 | 2.2614 | 6.9028 | 0.0089 | 0.0002 | 7.2111 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0629 | 1.5067 | 4.748 | 0.0101 | 0.0008 | 7.3199 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.06 | 1.4467 | 7.7416 | 0.0008 | 0.0003 | 7.3281 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1552 | 4.3401 | 8.3729 | 0.0366 | 0.0023 | 11.849 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1366 | 3.7173 | 6.086 | 0.0233 | 0.0042 | 12.281 |
