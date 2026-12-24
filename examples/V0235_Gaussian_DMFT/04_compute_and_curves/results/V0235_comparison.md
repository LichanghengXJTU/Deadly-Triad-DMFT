# V0235 macro and micro comparison

Gaussian DMFT integrates observables over the predicted field law. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2.

Of 104 conditions, 101 have a paired checkpoint and 3 have none. The count with exactly one checkpoint is 3. Numerical failures affected 0 conditions.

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
| All conditions | 104 | 0.2608 (101) | 0.5507 (101) | 3.4409 (101) | 0.0732 (101) | 0.048 (101) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.3511 (16) | 0.9067 (16) | 2.489 (16) | 0.1475 (16) | 0.1041 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.3186 (20) | 1.2159 (20) | 3.3937 (20) | 0.1135 (20) | 0.0745 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.37265 (12) | 0.7724 (12) | 2.241 (12) | 0.52455 (12) | 0.35725 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.1271 (14) | 0.2834 (14) | 5.3916 (14) | 0.0188 (14) | 0.0119 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.1227 (13) | 0.3068 (13) | 5.1172 (13) | 0.0342 (13) | 0.0256 (13) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.16755 (12) | 0.41445 (12) | 5.1996 (12) | 0.07415 (12) | 0.0459 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.36405 (14) | 0.75775 (14) | 2.2133 (14) | 0.16675 (14) | 0.1265 (14) |

## Paired measurements by condition

[Atlas](V0235_all_conditions_atlas.png) · [All observables and event times](V0235_grid_all_conditions_metrics.csv) · [Contrast panels](V0235_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1185 | 0.2618 | 6.1644 | 0.0529 | 0.0386 | 18.608 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1129 | 0.2756 | 6.0049 | 0.0465 | 0.0339 | 18.691 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0912 | 0.2404 | 3.4748 | 0.0227 | 0.0181 | 17.821 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0652 | 0.1898 | 2.8167 | 0.0288 | 0.018 | 14.346 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3055 | 0.5329 | 2.0369 | 0.2748 | 0.2109 | 61.018 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5481 | 0.911 | 2.6538 | 0.165 | 0.1224 | 61.582 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4779 | 0.9024 | 1.843 | 0.5696 | 0.409 | 77.102 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6395 | 0.8699 | 1.6738 | 0.8292 | 0.5944 | 81.37 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.289 | 0.8581 | 1.4787 | 0.2252 | 0.1466 | 80.988 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5462 | 1.7125 | 2.0302 | 0.1626 | 0.1097 | 81.395 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3605 | 1.0192 | 1.5266 | 0.2811 | 0.2166 | 87.899 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6089 | 1.4466 | 3.1088 | 1.0891 | 0.7884 | 79.428 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3417 | 0.9844 | 2.6196 | 0.0789 | 0.0452 | 78.971 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5759 | 1.3634 | 2.3585 | 0.1324 | 0.0985 | 79.331 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6085 | 2.0318 | 3.1679 | 0.0857 | 0.0561 | 84.936 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3283 | 1.1562 | 2.0985 | 0.1108 | 0.0582 | 78.85 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1229 | 0.3091 | 5.4344 | 0.0377 | 0.0297 | 18.348 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2777 | 0.5641 | 1.6803 | 0.1026 | 0.0705 | 63.846 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2608 | 0.872 | 4.0722 | 0.0599 | 0.0479 | 89.138 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.5247 | 1.49 | 3.3466 | 0.0118 | 0.0053 | 89.252 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1174 | 0.3274 | 4.8542 | 0.0204 | 0.0157 | 17.921 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3202 | 0.5507 | 2.0308 | 0.1946 | 0.1513 | 62.848 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.2107 | 2.5757 | 2.7352 | 0.0582 | 0.0403 | 89.036 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.7146 | 2.4882 | 2.1209 | 0.0292 | 0.022 | 87.862 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1196 | 0.2769 | 6.0244 | 0.0084 | 0.0048 | 19.017 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5744 | 0.9381 | 2.3073 | 0.5629 | 0.4067 | 61.846 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3266 | 0.9417 | 2.1553 | 0.0651 | 0.0438 | 80.535 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.429 | 1.5004 | 2.3067 | 0.1901 | 0.1308 | 79.127 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1126 | 0.2618 | 4.388 | 0.1705 | 0.1121 | 19.591 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.317 | 0.5096 | 2.4007 | 0.1244 | 0.0785 | 67.542 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6915 | 2.3553 | 3.4409 | 0.1999 | 0.1293 | 99.535 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7157 | 1.8989 | 2.3652 | 0.0507 | 0.0221 | 95.472 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 197 | 1 | 4 | micro half split | 0.1859 | 1.5673 | 4.9092 | 2.4387 | 1.3891 | 23.431 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 87 | 1 | 2 | micro half split | 0.1342 | 2.5376 | 6.2678 | 2.539 | 2.3284 | 16.31 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 432 | 2 | 9 | gaussian pole | 4.2931 | 6.8814 | 6.8848 | 2.5985 | 2.7079 | 205.03 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 241 | 1 | 5 | micro half split | 0.1107 | 5.5719 | 7.9026 | 1.804 | 1.6051 | 12.555 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3367 | 0.5885 | 2.241 | 0.3117 | 0.2115 | 62.775 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3186 | 0.5251 | 2.5425 | 0.0892 | 0.0555 | 63.11 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4829 | 0.8179 | 1.8468 | 0.546 | 0.406 | 79.068 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3314 | 0.6364 | 1.559 | 2.5865 | 1.8683 | 84.024 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3212 | 0.8843 | 2.2738 | 0.0732 | 0.048 | 64.113 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3987 | 0.7772 | 2.4067 | 0.5031 | 0.3411 | 63.87 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4588 | 0.9455 | 2.2411 | 0.4586 | 0.2925 | 80.79 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5759 | 0.798 | 2.182 | 1.4124 | 1.0546 | 85.972 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3466 | 0.5756 | 2.3184 | 0.4695 | 0.317 | 67.388 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5503 | 0.7676 | 1.8334 | 0.5768 | 0.3734 | 67.129 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.8676 | 1.2869 | 2.7498 | 0.735 | 0.4711 | 86.771 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3089 | 0.5527 | 1.9593 | 2.2507 | 1.4938 | 92.765 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1696 | 0.3375 | 7.6038 | 0.0164 | 0.0108 | 18.472 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1144 | 0.2617 | 6.7048 | 0.0082 | 0.0054 | 18.776 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1148 | 0.2381 | 5.9549 | 0.0304 | 0.0221 | 19.055 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1131 | 0.2692 | 5.7093 | 0.0214 | 0.0141 | 19.14 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1247 | 0.2833 | 5.4347 | 0.0212 | 0.013 | 19.18 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1353 | 0.407 | 5.3484 | 0.0158 | 0.0102 | 19.26 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1243 | 0.2752 | 4.4096 | 0.0362 | 0.0259 | 19.492 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1295 | 0.2954 | 4.3319 | 0.0092 | 0.0053 | 19.718 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1743 | 0.4819 | 13.783 | 0.2942 | 0.2214 | 21.246 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1365 | 0.4864 | 6.2231 | 0.0216 | 0.0167 | 20.768 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.131 | 0.3165 | 4.8853 | 0.0145 | 0.0104 | 20.128 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1308 | 0.2835 | 5.33 | 0.1024 | 0.0738 | 18.557 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1068 | 0.2236 | 4.542 | 0.0034 | 0.0014 | 13.202 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0711 | 0.1881 | 4.4241 | 0.0021 | 0.0007 | 9.3706 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.1289 | 0.3068 | 5.2177 | 0.0115 | 0.0065 | 18.922 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.1557 | 0.3412 | 5.0262 | 0.0091 | 0.0065 | 18.968 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1687 | 0.341 | 5.1473 | 0.0104 | 0.0072 | 18.96 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1134 | 0.2652 | 5.1172 | 0.0856 | 0.0617 | 19.068 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1843 | 0.3893 | 5.3031 | 0.0474 | 0.0324 | 19.252 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1218 | 0.2822 | 4.9491 | 0.0359 | 0.0256 | 19.582 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1227 | 0.3595 | 4.6276 | 0.0159 | 0.0124 | 20.179 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1618 | 0.3269 | 4.0057 | 0.0478 | 0.0267 | 21.559 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1324 | 0.331 | 4.4334 | 0.0565 | 0.0354 | 19.541 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1127 | 0.2344 | 5.09 | 0.0413 | 0.0304 | 18.177 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1063 | 0.2633 | 5.1423 | 0.0342 | 0.0294 | 17.455 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1145 | 0.2605 | 5.3804 | 0.0196 | 0.0178 | 17.047 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1075 | 0.2672 | 7.3076 | 0.0053 | 0.0056 | 17.245 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | micro half split | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.118 | 0.2372 | 6.1871 | 0.0006 | 0.0004 | 17.672 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1351 | 0.3192 | 5.91 | 0.0039 | 0.003 | 17.771 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1144 | 0.3018 | 5.2512 | 0.0345 | 0.0255 | 18.214 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1332 | 0.2757 | 5.1479 | 0.0046 | 0.0034 | 18.912 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1234 | 0.2738 | 5.3993 | 0.056 | 0.0381 | 20.406 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1512 | 0.3985 | 6.934 | 0.1064 | 0.0537 | 23.438 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1839 | 0.4304 | 7.8042 | 0.1924 | 0.0698 | 27.233 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2966 | 0.8602 | 1.7467 | 0.0171 | 0.0136 | 37.275 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2957 | 0.5975 | 1.4265 | 0.0923 | 0.0681 | 51.311 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4533 | 0.6887 | 2.3292 | 0.467 | 0.3172 | 65.186 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4307 | 0.6144 | 3.0448 | 1.0894 | 0.7459 | 70.037 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8664 | 1.1156 | 3.4068 | 3.1586 | 2.3994 | 71.59 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3479 | 1.7673 | 18.401 | 0.0332 | 0.0238 | 18.252 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.197 | 1.5547 | 8.6274 | 0.0264 | 0.0208 | 18.184 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7938 | 1.0266 | 5.6358 | 0.0033 | 0.0025 | 18.614 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6264 | 0.7973 | 3.8627 | 0.0152 | 0.0096 | 18.611 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.309 | 0.422 | 2.1472 | 0.0149 | 0.0116 | 18.579 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1632 | 0.2508 | 1.6814 | 0.0182 | 0.0136 | 18.663 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0862 | 0.1762 | 2.2608 | 0.0723 | 0.0522 | 18.611 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4191 | 0.9344 | 2.3721 | 4.2161 | 3.0875 | 63.154 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2922 | 0.7182 | 2.276 | 3.7649 | 2.7971 | 64.85 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2367 | 0.5005 | 2.1019 | 0.2612 | 0.2008 | 64.272 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4278 | 0.6113 | 1.7313 | 2.8504 | 2.0209 | 65.357 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2152 | 0.4219 | 1.6214 | 0.5684 | 0.4114 | 64.955 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4807 | 1.4415 | 2.1657 | 1.4366 | 1.0129 | 98.323 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2304 | 1.0613 | 1.4204 | 2.5813 | 1.8362 | 101.21 |
