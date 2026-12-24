# V0226 macro and micro comparison

Gaussian DMFT integrates observables over the predicted field law. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2.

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
| All conditions | 104 | 0.35065 (102) | 0.5057 (102) | 3.1935 (102) | 0.1709 (102) | 0.14295 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.7242 (16) | 0.97415 (16) | 2.3124 (16) | 0.4813 (16) | 0.3079 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.53905 (20) | 0.9013 (20) | 2.718 (20) | 0.4 (20) | 0.23405 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.47175 (12) | 0.7566 (12) | 1.7892 (12) | 1.1904 (12) | 1.0147 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.17175 (14) | 0.2762 (14) | 5.8964 (14) | 0.05975 (14) | 0.0775 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.18845 (14) | 0.2981 (14) | 5.3835 (14) | 0.11655 (14) | 0.1198 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.28725 (12) | 0.4042 (12) | 5.4672 (12) | 0.11435 (12) | 0.1608 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.4681 (14) | 0.7863 (14) | 2.0526 (14) | 0.12475 (14) | 0.088 (14) |

## Paired measurements by condition

[Atlas](V0226_all_conditions_atlas.png) · [All observables and event times](V0226_grid_all_conditions_metrics.csv) · [Contrast panels](V0226_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1843 | 0.2597 | 6.382 | 0.0345 | 0.0624 | 44.008 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1885 | 0.2774 | 6.1954 | 0.0664 | 0.086 | 44.069 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1525 | 0.2331 | 3.4509 | 0.0211 | 0.0112 | 44.158 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1266 | 0.1954 | 2.4606 | 0.0597 | 0.1091 | 42.526 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3633 | 0.5307 | 1.4231 | 0.9894 | 0.5643 | 71.012 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8025 | 0.9903 | 2.632 | 1.6236 | 1.3397 | 71.588 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6959 | 1.0051 | 1.3839 | 0.8194 | 0.8433 | 92.544 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8909 | 0.958 | 0.9998 | 0.1336 | 0.0611 | 98.343 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7804 | 0.9916 | 1.2703 | 0.1764 | 0.3415 | 195.25 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.021 | 1.525 | 2.4244 | 1.0459 | 0.6752 | 195.63 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5693 | 0.9575 | 1.452 | 2.5294 | 2.4558 | 193.49 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1754 | 1.4544 | 2.9361 | 0.6694 | 0.0745 | 185.62 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6292 | 0.946 | 2.2004 | 0.3017 | 0.2743 | 174.52 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.813 | 1.0814 | 1.5311 | 0.6609 | 0.6234 | 174.89 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3427 | 2.2372 | 2.8766 | 0.9442 | 0.9938 | 173.72 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7525 | 1.2326 | 1.5037 | 0.0486 | 0.0458 | 168.45 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2903 | 0.3079 | 5.4955 | 0.0785 | 0.1141 | 77.921 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4521 | 0.5331 | 1.8436 | 1.192 | 0.7984 | 86.877 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.651 | 0.8879 | 2.8899 | 0.0961 | 0.0157 | 187.08 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.1658 | 1.612 | 2.5461 | 0.2118 | 0.2334 | 182.12 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3006 | 0.3292 | 4.81 | 0.0153 | 0.0453 | 74.575 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4699 | 0.5395 | 2.1717 | 1.3503 | 1.3969 | 93.106 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 2.0675 | 2.5204 | 2.3692 | 0.4004 | 0.4839 | 188.42 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.7203 | 2.4473 | 2.2887 | 0.1901 | 0.0537 | 178.33 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1712 | 0.2768 | 6.2837 | 0.1615 | 0.1367 | 32.921 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6805 | 0.9147 | 1.4106 | 0.3996 | 0.2347 | 73.259 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.498 | 0.6905 | 2.0088 | 0.6979 | 0.3825 | 199.25 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.8477 | 1.4519 | 2.0816 | 0.0606 | 0.1079 | 169.22 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1583 | 0.2563 | 4.938 | 0.0135 | 0.1094 | 32.979 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3737 | 0.535 | 1.7627 | 0.4448 | 0.2286 | 79.005 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.4527 | 2.6165 | 4.392 | 0.6809 | 0.3004 | 201.32 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.1298 | 2.0713 | 1.898 | 0.1 | 0.055 | 169.63 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.5084 | 0.7279 | 59.179 | 1.5573 | 2.1642 | 54.272 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 89 | 1 | 2 | gaussian pole | 0.5419 | 2.146 | 6.0157 | 7.3396 | 7.4927 | 71.203 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 81 | 1 | 2 | gaussian pole | 0.5362 | 3.5917 | 6.2911 | 1.206 | 1.7454 | 70.958 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 349 | 2 | 7 | micro half split | 2.2868 | 4.039 | 11.099 | 1.2182 | 0.6583 | 183.74 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3834 | 0.5278 | 1.8002 | 1.8894 | 1.6749 | 73.023 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3379 | 0.4608 | 2.3708 | 0.9384 | 0.2105 | 73.486 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.572 | 0.9998 | 2.3561 | 0.9787 | 1.0097 | 93.706 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3343 | 0.4776 | 1.5225 | 2.2215 | 2.0823 | 100.2 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3688 | 0.8077 | 2.5908 | 0.7674 | 0.6406 | 73.011 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5392 | 0.8261 | 1.7782 | 0.202 | 0.7823 | 72.852 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4973 | 0.8733 | 2.1934 | 0.7723 | 0.6349 | 93.546 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.9799 | 1.0461 | 1.0839 | 1.5344 | 1.1156 | 100.68 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3679 | 0.5821 | 1.5888 | 0.5957 | 1.1315 | 78.794 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5608 | 0.7055 | 1.5449 | 1.8377 | 1.0197 | 78.25 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.057 | 1.2901 | 2.5111 | 1.4021 | 0.6965 | 99.254 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4462 | 0.664 | 1.618 | 3.2668 | 2.8977 | 107.51 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2292 | 0.3393 | 7.6436 | 0.0135 | 0.0432 | 33.167 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1638 | 0.2652 | 6.9013 | 0.0169 | 0.0076 | 33.222 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1514 | 0.2345 | 6.2418 | 0.0243 | 0.0482 | 33.079 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1596 | 0.261 | 5.9314 | 0.0702 | 0.0914 | 32.992 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1697 | 0.2769 | 5.8614 | 0.0877 | 0.1514 | 33.16 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.218 | 0.4119 | 5.6657 | 0.0792 | 0.1303 | 33.087 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1696 | 0.2727 | 4.9749 | 0.1978 | 0.2925 | 33.114 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1738 | 0.2844 | 5.0183 | 0.1186 | 0.1089 | 33.123 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.2304 | 0.446 | 10.89 | 0.3997 | 0.4842 | 57.363 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.2265 | 0.459 | 9.4763 | 0.0283 | 0.0549 | 47.943 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1816 | 0.315 | 6.6201 | 0.0493 | 0.0636 | 38.449 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1754 | 0.2755 | 5.2804 | 0.08 | 0.0928 | 31.039 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1569 | 0.2206 | 4.3843 | 0.0139 | 0.0105 | 21.82 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.1321 | 0.1889 | 4.3595 | 0.0075 | 0.0008 | 19.359 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.3043 | 0.3043 | 5.3922 | 0.1654 | 0.1866 | 87.036 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.2821 | 0.3291 | 5.3439 | 0.1873 | 0.1627 | 65.995 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2428 | 0.3337 | 5.4013 | 0.2116 | 0.1422 | 44.234 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1513 | 0.2629 | 5.3814 | 0.0561 | 0.0419 | 28.22 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1937 | 0.3642 | 5.8295 | 0.0667 | 0.1233 | 21.13 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1353 | 0.2723 | 5.3292 | 0.147 | 0.1155 | 20.501 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1296 | 0.3309 | 5.4363 | 0.1513 | 0.1268 | 20.785 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2328 | 0.3076 | 5.1747 | 0.1987 | 0.1637 | 55.563 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2283 | 0.3216 | 5.2234 | 0.0122 | 0.0848 | 49.389 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1676 | 0.2266 | 5.303 | 0.0333 | 0.0376 | 45.688 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1825 | 0.2636 | 5.2096 | 0.0861 | 0.1163 | 42.869 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1832 | 0.2601 | 5.3857 | 0.0458 | 0.0538 | 40.505 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1725 | 0.2542 | 6.1238 | 0.0193 | 0.0256 | 38.744 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2008 | 0.2919 | 15.822 | 0.1513 | 0.1437 | 37.121 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1682 | 0.2311 | 6.831 | 0.0016 | 0.0014 | 41.806 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2224 | 0.3244 | 6.3311 | 0.0095 | 0.013 | 41.861 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.202 | 0.3041 | 5.5201 | 0.0839 | 0.0901 | 42.438 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1856 | 0.2614 | 5.4142 | 0.0765 | 0.0923 | 44.036 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1957 | 0.2771 | 5.8451 | 0.1448 | 0.1695 | 50.118 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2583 | 0.3737 | 7.4307 | 0.0548 | 0.1521 | 67.173 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3162 | 0.4347 | 8.43 | 0.2365 | 0.3093 | 94.821 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4523 | 0.6788 | 1.5202 | 0.0617 | 0.0646 | 69.804 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3357 | 0.4836 | 1.6248 | 0.3999 | 0.3863 | 70.081 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4683 | 0.5618 | 2.5125 | 0.3741 | 0.6102 | 70.754 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.338 | 0.4488 | 1.9095 | 3.2142 | 4.2092 | 72.137 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.0492 | 1.1594 | 2.2728 | 1.8467 | 2.0033 | 102.63 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5556 | 1.7571 | 22.195 | 0.115 | 0.1113 | 44.208 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.388 | 1.5607 | 10.373 | 0.0449 | 0.0188 | 43.401 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9176 | 1.0278 | 6.7386 | 0.0547 | 0.0619 | 44.408 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7176 | 0.7984 | 4.6357 | 0.0238 | 0.0647 | 44.192 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3638 | 0.418 | 2.234 | 0.0037 | 0.0076 | 43.909 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2059 | 0.251 | 1.533 | 0.0174 | 0.0165 | 44.139 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1276 | 0.1741 | 2.2827 | 0.0448 | 0.015 | 44.302 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.5302 | 0.8919 | 2.1024 | 0.4871 | 0.0314 | 70.454 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.3884 | 0.7742 | 1.7292 | 0.1835 | 0.3114 | 72.077 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.301 | 0.5924 | 1.8734 | 0.721 | 0.2704 | 71.587 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4407 | 0.5607 | 1.6385 | 0.945 | 0.9043 | 72.372 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2796 | 0.4591 | 1.6912 | 0.1345 | 0.1304 | 72.171 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.8801 | 1.3894 | 1.8949 | 0.5488 | 0.1177 | 194.7 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4955 | 1.0648 | 2.0027 | 1.9018 | 1.0555 | 198.2 |
