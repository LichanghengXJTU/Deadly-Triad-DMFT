# V0215 macro and micro comparison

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
| All conditions | 104 | 0.37395 (102) | 0.5371 (102) | 3.372 (102) | 0.07245 (102) | 0.047 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.60375 (16) | 0.8984 (16) | 2.2685 (16) | 0.1433 (16) | 0.10115 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.71135 (20) | 0.93775 (20) | 3.2935 (20) | 0.1113 (20) | 0.07295 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.4634 (12) | 0.76375 (12) | 2.0904 (12) | 0.53015 (12) | 0.3561 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.17085 (14) | 0.2751 (14) | 5.818 (14) | 0.01865 (14) | 0.01185 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.18635 (14) | 0.2985 (14) | 5.3621 (14) | 0.03505 (14) | 0.0262 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.28845 (12) | 0.4132 (12) | 5.4511 (12) | 0.07395 (12) | 0.0461 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.4676 (14) | 0.77095 (14) | 2.1789 (14) | 0.1651 (14) | 0.1258 (14) |

## Paired measurements by condition

[Atlas](V0215_all_conditions_atlas.png) · [All observables and event times](V0215_grid_all_conditions_metrics.csv) · [Contrast panels](V0215_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1837 | 0.2595 | 6.2197 | 0.0531 | 0.0387 | 43.676 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1872 | 0.2742 | 6.0821 | 0.0469 | 0.0342 | 43.738 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1574 | 0.2374 | 3.4446 | 0.0229 | 0.0183 | 43.832 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1214 | 0.1884 | 2.5544 | 0.0285 | 0.0179 | 42.093 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3513 | 0.4886 | 1.8458 | 0.2749 | 0.2109 | 75.445 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6708 | 0.9165 | 3.1243 | 0.1638 | 0.1212 | 76.158 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5915 | 0.8803 | 1.9452 | 0.5778 | 0.4132 | 95.336 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7173 | 0.8235 | 2.0851 | 0.8607 | 0.6196 | 102.29 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6014 | 0.816 | 1.4256 | 0.224 | 0.1462 | 196.16 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.092 | 1.7377 | 2.1836 | 0.1563 | 0.1051 | 196.21 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6619 | 1.0432 | 1.4882 | 0.2738 | 0.2123 | 195 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.0396 | 1.2947 | 2.7044 | 1.0848 | 0.7864 | 186.22 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6061 | 0.9198 | 2.3534 | 0.0771 | 0.0443 | 174.45 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9666 | 1.2647 | 2.1047 | 0.1303 | 0.0972 | 175.08 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.2204 | 2.0267 | 3.2328 | 0.0939 | 0.0616 | 174.55 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5355 | 1.0066 | 1.6561 | 0.1013 | 0.0516 | 168.38 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2916 | 0.3092 | 5.4862 | 0.0379 | 0.0299 | 77.629 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4922 | 0.565 | 1.5798 | 0.1008 | 0.0694 | 113.74 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.6024 | 0.871 | 4.0442 | 0.0587 | 0.047 | 186.57 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.9979 | 1.4713 | 3.2875 | 0.0119 | 0.0052 | 182.04 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2981 | 0.3264 | 4.8453 | 0.0205 | 0.0158 | 74.306 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4786 | 0.5495 | 2.03 | 0.1956 | 0.1518 | 101.87 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 2.0606 | 2.5437 | 2.6506 | 0.058 | 0.0401 | 188.69 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.748 | 2.5033 | 2.1111 | 0.0289 | 0.0219 | 178.68 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1693 | 0.2763 | 6.1727 | 0.0086 | 0.0049 | 32.56 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7013 | 0.9659 | 2.0568 | 0.5652 | 0.4079 | 76.231 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7214 | 0.9096 | 1.7664 | 0.0633 | 0.043 | 200.45 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7939 | 1.5543 | 1.9298 | 0.1909 | 0.1317 | 169.63 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1574 | 0.2575 | 5.0009 | 0.1701 | 0.1118 | 32.591 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3668 | 0.5097 | 2.3392 | 0.1218 | 0.0765 | 77.448 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.0853 | 2.2887 | 3.2995 | 0.1987 | 0.1282 | 202.09 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.1107 | 1.8857 | 2.2768 | 0.0527 | 0.0232 | 170.27 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.3341 | 0.5536 | 42.346 | 2.3138 | 1.384 | 53.103 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 3.0918 | 3.4832 | 21.706 | 7.6763 | 7.41 | 79.002 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 8.7413 | 9.5605 | 16.031 | 6.4209 | 6.1918 | 191.82 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 9.4916 | 10.428 | 15.435 | 5.9053 | 5.427 | 180.12 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3909 | 0.5481 | 1.6674 | 0.3141 | 0.2126 | 76.164 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3811 | 0.5261 | 2.4731 | 0.0881 | 0.0552 | 76.726 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.567 | 0.8134 | 1.7599 | 0.5554 | 0.4128 | 95.627 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4518 | 0.6726 | 1.6894 | 2.6252 | 1.8974 | 103.08 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4107 | 0.8713 | 2.3809 | 0.0724 | 0.047 | 76.705 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.475 | 0.7552 | 2.2789 | 0.5049 | 0.3416 | 76.442 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5997 | 0.9781 | 2.133 | 0.4778 | 0.3047 | 95.918 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7091 | 0.83 | 2.5549 | 1.4487 | 1.0809 | 104.03 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4082 | 0.5823 | 2.0478 | 0.4685 | 0.3163 | 77.199 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6193 | 0.7723 | 1.7195 | 0.5705 | 0.3706 | 76.682 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.995 | 1.3125 | 2.4741 | 0.7372 | 0.4724 | 98.316 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4005 | 0.59 | 1.7989 | 2.227 | 1.4762 | 106.16 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2264 | 0.3332 | 7.5342 | 0.0165 | 0.0109 | 32.79 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1601 | 0.2584 | 6.7299 | 0.0083 | 0.0055 | 32.82 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1526 | 0.2349 | 6.175 | 0.0307 | 0.0223 | 32.705 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1606 | 0.2669 | 5.8527 | 0.0211 | 0.014 | 32.612 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1677 | 0.2756 | 5.7833 | 0.021 | 0.0128 | 32.785 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2132 | 0.4004 | 5.7014 | 0.0161 | 0.0104 | 32.718 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.167 | 0.2688 | 5.0174 | 0.0357 | 0.0256 | 32.753 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1787 | 0.2913 | 5.067 | 0.0087 | 0.005 | 32.735 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.227 | 0.4378 | 10.863 | 0.2786 | 0.2095 | 56.909 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.2329 | 0.4751 | 9.5039 | 0.0208 | 0.0158 | 47.493 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1798 | 0.3063 | 6.55 | 0.0137 | 0.0097 | 38.076 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.174 | 0.2746 | 5.455 | 0.1024 | 0.0738 | 30.759 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1564 | 0.2201 | 4.4352 | 0.0034 | 0.0014 | 21.629 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.131 | 0.1869 | 4.3979 | 0.0021 | 0.0007 | 19.282 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.3057 | 0.3057 | 5.399 | 0.0117 | 0.0066 | 86.674 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.2865 | 0.3347 | 5.3242 | 0.0091 | 0.0065 | 65.675 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2441 | 0.3353 | 5.3414 | 0.0106 | 0.0074 | 43.948 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1501 | 0.2611 | 5.3715 | 0.0849 | 0.0612 | 27.784 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.191 | 0.3585 | 5.801 | 0.0472 | 0.0322 | 20.522 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1356 | 0.2761 | 5.4219 | 0.036 | 0.0257 | 20.34 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1289 | 0.327 | 5.5535 | 0.0159 | 0.0125 | 20.556 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2341 | 0.3072 | 5.2166 | 0.0476 | 0.0267 | 55.055 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2295 | 0.3235 | 5.2434 | 0.0566 | 0.0355 | 49.101 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1666 | 0.2257 | 5.217 | 0.0413 | 0.0304 | 45.425 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1817 | 0.2622 | 5.1557 | 0.0341 | 0.0293 | 42.66 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1805 | 0.2577 | 5.3527 | 0.0196 | 0.0179 | 40.326 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1713 | 0.2528 | 6.1994 | 0.0053 | 0.0056 | 38.573 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2004 | 0.2913 | 13.482 | 0.0523 | 0.0451 | 36.953 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1682 | 0.2312 | 6.8399 | 0.0006 | 0.0004 | 41.601 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2175 | 0.3167 | 6.3603 | 0.0039 | 0.003 | 41.627 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1991 | 0.2997 | 5.5122 | 0.0346 | 0.0255 | 42.198 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1851 | 0.2607 | 5.39 | 0.0044 | 0.0033 | 43.718 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1923 | 0.2719 | 5.7693 | 0.0559 | 0.038 | 49.579 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2684 | 0.3976 | 7.3639 | 0.1069 | 0.0542 | 66.314 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3085 | 0.4288 | 8.4004 | 0.1909 | 0.07 | 94.237 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4665 | 0.8591 | 1.7315 | 0.0171 | 0.0136 | 76.879 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3896 | 0.6068 | 1.5079 | 0.092 | 0.0679 | 76.704 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5346 | 0.683 | 1.9451 | 0.4734 | 0.3218 | 76.356 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5557 | 0.6455 | 2.1082 | 1.0904 | 0.7445 | 78.702 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7053 | 0.7891 | 2.4055 | 2.9878 | 2.2673 | 110.88 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5643 | 1.7664 | 21.71 | 0.0332 | 0.0238 | 43.997 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3832 | 1.5546 | 10.159 | 0.0264 | 0.0208 | 43.152 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9156 | 1.0264 | 6.5853 | 0.0033 | 0.0026 | 44.107 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7162 | 0.797 | 4.4941 | 0.015 | 0.0094 | 43.858 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3649 | 0.4202 | 2.2007 | 0.0153 | 0.0119 | 43.592 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2055 | 0.2504 | 1.5797 | 0.0182 | 0.0137 | 43.806 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.126 | 0.172 | 2.2848 | 0.0725 | 0.0524 | 44.006 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.5669 | 0.9652 | 2.3773 | 4.2308 | 3.0986 | 74.733 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4151 | 0.7449 | 2.1571 | 3.7793 | 2.8065 | 76.416 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.302 | 0.5018 | 1.9414 | 0.2577 | 0.1992 | 75.828 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4885 | 0.6104 | 1.6373 | 2.8616 | 2.0274 | 77.034 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2411 | 0.3906 | 1.5503 | 0.572 | 0.4113 | 76.681 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.917 | 1.4354 | 2.0913 | 1.4328 | 1.0097 | 195.78 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4467 | 1.0638 | 1.2848 | 2.5751 | 1.8323 | 199.47 |
