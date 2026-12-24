# V0209 macro and micro comparison

Gaussian DMFT integrates observables over the predicted field law. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2. The Gaussian auxiliary update in Step 08 matches the first two conditional moments. In cells with a zero-reward atom, Step 10 uses the sampled reward to separate paths that have only seen zero rewards from paths that have seen a nonzero reward. The solver carries the two masses and their moments separately.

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
| All conditions | 104 | 0.1173 (102) | 0.20655 (102) | 4.3525 (102) | 0.0101 (102) | 0.00725 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.1628 (16) | 0.28555 (16) | 3.09 (16) | 0.0247 (16) | 0.01655 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.1754 (20) | 0.46745 (20) | 4.1865 (20) | 0.0271 (20) | 0.01995 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.10845 (12) | 0.2221 (12) | 4.0816 (12) | 0.03275 (12) | 0.02175 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.0976 (14) | 0.16645 (14) | 5.2833 (14) | 0.0057 (14) | 0.0044 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.1002 (14) | 0.16165 (14) | 4.7451 (14) | 0.003 (14) | 0.00215 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.1001 (12) | 0.19005 (12) | 4.8305 (12) | 0.0053 (12) | 0.00455 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.16515 (14) | 0.32125 (14) | 3.2173 (14) | 0.0165 (14) | 0.0131 (14) |

## Paired measurements by condition

[Atlas](V0209_all_conditions_atlas.png) · [All observables and event times](V0209_grid_all_conditions_metrics.csv) · [Contrast panels](V0209_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1089 | 0.1589 | 5.5638 | 0.002 | 0.0012 | 25.505 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1121 | 0.1658 | 5.7313 | 0.0014 | 0.0006 | 25.571 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0915 | 0.1332 | 3.9429 | 0.0061 | 0.0044 | 25.729 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0876 | 0.1329 | 2.4056 | 0.0068 | 0.0051 | 24.981 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1192 | 0.2076 | 3.893 | 0.0082 | 0.0056 | 17.673 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.106 | 0.1875 | 3.7672 | 0.006 | 0.0033 | 17.703 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1297 | 0.2211 | 2.7848 | 0.0095 | 0.0064 | 17.35 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1059 | 0.2126 | 2.6834 | 0.0231 | 0.0141 | 16.125 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2162 | 0.5335 | 3.5592 | 0.028 | 0.0217 | 36.988 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2346 | 0.4441 | 3.2024 | 0.0682 | 0.0663 | 37.001 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2082 | 0.35 | 2.0548 | 0.048 | 0.036 | 28.741 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2637 | 0.549 | 2.4159 | 0.1498 | 0.1168 | 26.528 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2025 | 0.4423 | 3.2139 | 0.0263 | 0.019 | 35.003 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2387 | 0.4119 | 2.9777 | 0.0437 | 0.0398 | 34.888 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1959 | 0.651 | 1.9541 | 0.0484 | 0.041 | 26.934 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2101 | 0.3607 | 1.8755 | 0.0965 | 0.0617 | 25.618 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1197 | 0.1268 | 5.027 | 0.0016 | 0.0013 | 43.176 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1381 | 0.159 | 4.0407 | 0.0087 | 0.0044 | 40.109 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2977 | 0.4672 | 2.5581 | 0.0692 | 0.0597 | 56.704 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2897 | 0.4911 | 3.1479 | 0.0313 | 0.0207 | 55.413 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1255 | 0.1367 | 4.5515 | 0.0043 | 0.0037 | 40.791 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.147 | 0.1694 | 7.6807 | 0.0286 | 0.0238 | 42.445 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2176 | 0.3711 | 2.6866 | 0.0256 | 0.0239 | 44.298 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2688 | 0.4717 | 2.5199 | 0.0134 | 0.0089 | 42.936 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0971 | 0.1662 | 5.7032 | 0.0033 | 0.0023 | 19.789 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1054 | 0.215 | 3.9405 | 0.0137 | 0.0095 | 14.481 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3162 | 0.72 | 2.9932 | 0.0714 | 0.0574 | 40.079 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2365 | 0.5346 | 3.1111 | 0.034 | 0.0303 | 36.382 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0963 | 0.1701 | 4.3322 | 0.0104 | 0.0077 | 19.758 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1144 | 0.2256 | 14.968 | 0.0242 | 0.0192 | 22.91 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1616 | 0.486 | 3.154 | 0.0334 | 0.0192 | 37.153 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1814 | 0.4677 | 2.8575 | 0.0229 | 0.0165 | 33.494 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.1694 | 0.4714 | 10.039 | 0.0507 | 0.0426 | 54.124 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 3.1237 | 3.7417 | 47.682 | 2.049 | 1.3742 | 73.412 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 4.8325 | 5.9707 | 14.1 | 7.8704 | 7.3405 | 52.645 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 4.0877 | 5.1611 | 14.813 | 6.6214 | 5.9638 | 50.19 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1098 | 0.2356 | 4.4405 | 0.0356 | 0.0256 | 14.684 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1071 | 0.2509 | 3.9235 | 0.0117 | 0.0068 | 14.704 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1148 | 0.228 | 2.6839 | 0.0192 | 0.0166 | 14.566 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0916 | 0.1677 | 2.7 | 0.0323 | 0.0179 | 13.55 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1188 | 0.2251 | 4.0245 | 0.0174 | 0.0179 | 15.178 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1046 | 0.2191 | 4.1388 | 0.0162 | 0.0118 | 15.249 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0836 | 0.1795 | 2.8853 | 0.0072 | 0.003 | 15.006 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0703 | 0.1396 | 2.0587 | 0.0397 | 0.0284 | 13.941 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1048 | 0.2123 | 15.091 | 0.0662 | 0.0658 | 22.962 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1185 | 0.2417 | 15.314 | 0.0332 | 0.0261 | 23.018 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1817 | 0.2967 | 13.6 | 0.0664 | 0.0576 | 22.463 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1238 | 0.1865 | 11.098 | 0.1265 | 0.0869 | 21.012 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1118 | 0.1804 | 7.5397 | 0.0047 | 0.0037 | 19.882 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1265 | 0.2313 | 6.4288 | 0.0046 | 0.0036 | 19.735 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0872 | 0.1483 | 5.7163 | 0.0016 | 0.0006 | 19.853 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0903 | 0.1542 | 5.3918 | 0.007 | 0.0055 | 19.832 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1054 | 0.1742 | 5.1748 | 0.0072 | 0.0058 | 19.821 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0893 | 0.1534 | 4.9427 | 0.0022 | 0.0018 | 19.773 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1005 | 0.1772 | 4.6971 | 0.0079 | 0.0064 | 19.866 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0947 | 0.1481 | 4.2861 | 0.0071 | 0.0056 | 19.856 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1709 | 0.3652 | 10.008 | 0.0112 | 0.009 | 57.652 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1641 | 0.3602 | 8.1662 | 0.0037 | 0.0016 | 41.024 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.125 | 0.2607 | 5.6038 | 0.0067 | 0.0056 | 25.811 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0941 | 0.1587 | 4.5519 | 0.0068 | 0.0051 | 18.18 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.075 | 0.1269 | 4.3321 | 0.0016 | 0.0009 | 11.505 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0752 | 0.1129 | 3.9289 | 0.0023 | 0.0014 | 9.6016 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.132 | 0.132 | 4.6086 | 0.0034 | 0.0024 | 49.443 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.1312 | 0.152 | 4.8563 | 0.0019 | 0.001 | 37.744 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1212 | 0.1729 | 4.837 | 0.0017 | 0.001 | 25.607 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.0901 | 0.1746 | 4.7101 | 0.0033 | 0.0021 | 16.915 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.0809 | 0.1698 | 4.6766 | 0.0032 | 0.0022 | 13.094 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.0758 | 0.1669 | 4.7802 | 0.0024 | 0.0019 | 10.898 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.0829 | 0.2301 | 4.4961 | 0.0021 | 0.0012 | 11.448 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1421 | 0.2055 | 4.65 | 0.006 | 0.0037 | 36.615 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1136 | 0.1609 | 4.7901 | 0.0074 | 0.0053 | 30.084 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1111 | 0.1584 | 4.5321 | 0.0033 | 0.0027 | 26.074 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0895 | 0.13 | 4.9917 | 0.0013 | 0.0009 | 23.5 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.092 | 0.1386 | 4.6715 | 0.0028 | 0.0027 | 22.038 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0857 | 0.1355 | 4.9674 | 0.0016 | 0.0019 | 20.658 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1084 | 0.1624 | 32.582 | 0.0438 | 0.0381 | 19.71 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0815 | 0.1206 | 5.0554 | 0.0003 | 0.0002 | 22.484 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0974 | 0.1417 | 4.929 | 0.0022 | 0.0017 | 22.539 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0887 | 0.1318 | 4.732 | 0.0031 | 0.0024 | 23.474 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0962 | 0.1421 | 5.1129 | 0.0023 | 0.0015 | 25.445 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1275 | 0.1871 | 5.7428 | 0.0048 | 0.0042 | 31.791 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2429 | 0.3852 | 8.0075 | 0.0058 | 0.0049 | 50.024 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2611 | 0.3584 | 9.2805 | 0.0088 | 0.005 | 75.869 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0732 | 0.1975 | 3.9246 | 0.0018 | 0.0013 | 11.56 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.084 | 0.193 | 4.2626 | 0.0092 | 0.0077 | 11.641 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1028 | 0.1949 | 4.0008 | 0.016 | 0.0134 | 19.604 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1294 | 0.1744 | 4.2025 | 0.0302 | 0.0249 | 34.55 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2027 | 0.2315 | 4.3728 | 0.1811 | 0.1615 | 47.046 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5538 | 1.7418 | 11.129 | 0.0267 | 0.0197 | 25.678 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3776 | 1.5424 | 5.5951 | 0.0269 | 0.0212 | 25.312 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9007 | 1.0033 | 4.0624 | 0.0146 | 0.0116 | 25.486 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7194 | 0.8004 | 3.1364 | 0.0147 | 0.012 | 25.65 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3643 | 0.4198 | 1.8877 | 0.0023 | 0.0018 | 25.598 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1912 | 0.2227 | 1.6924 | 0.0022 | 0.0019 | 25.54 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0929 | 0.1107 | 1.5638 | 0.0031 | 0.0023 | 25.544 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0984 | 0.1877 | 2.9035 | 0.0098 | 0.0125 | 17.51 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1161 | 0.2206 | 3.2982 | 0.0183 | 0.0138 | 17.706 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1018 | 0.1867 | 3.7585 | 0.0256 | 0.0137 | 17.491 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0996 | 0.1998 | 3.9889 | 0.0344 | 0.0304 | 17.541 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0998 | 0.2138 | 3.8143 | 0.0121 | 0.0048 | 17.591 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.3146 | 0.9173 | 2.0074 | 0.0454 | 0.0429 | 28.834 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1391 | 0.4631 | 1.7208 | 0.0953 | 0.0698 | 29.353 |
