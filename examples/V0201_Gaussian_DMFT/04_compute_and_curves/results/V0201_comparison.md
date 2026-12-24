# V0201 macro and micro comparison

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
| All conditions | 104 | 0.1168 (102) | 0.18845 (102) | 5.0899 (102) | 0.01085 (102) | 0.007 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.17095 (16) | 0.32195 (16) | 3.8656 (16) | 0.02345 (16) | 0.01635 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.1798 (20) | 0.47445 (20) | 4.8559 (20) | 0.0269 (20) | 0.02185 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.10085 (12) | 0.21035 (12) | 13.213 (12) | 0.02455 (12) | 0.0201 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.09675 (14) | 0.1638 (14) | 5.3453 (14) | 0.0057 (14) | 0.0044 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.10005 (14) | 0.16055 (14) | 4.8471 (14) | 0.003 (14) | 0.0022 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.1027 (12) | 0.1714 (12) | 5.4642 (12) | 0.00535 (12) | 0.0046 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.1644 (14) | 0.3215 (14) | 5.3566 (14) | 0.01575 (14) | 0.01175 (14) |

## Paired measurements by condition

[Atlas](V0201_all_conditions_atlas.png) · [All observables and event times](V0201_grid_all_conditions_metrics.csv) · [Contrast panels](V0201_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1096 | 0.1602 | 5.5594 | 0.002 | 0.0012 | 25.37 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1122 | 0.1668 | 5.7449 | 0.0014 | 0.0007 | 25.438 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0916 | 0.1336 | 3.9377 | 0.006 | 0.0043 | 25.581 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.09 | 0.1375 | 2.4189 | 0.007 | 0.0052 | 24.787 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.106 | 0.1672 | 10.043 | 0.0179 | 0.013 | 21.889 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1003 | 0.1656 | 9.9768 | 0.0075 | 0.0046 | 21.865 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1178 | 0.1751 | 6.8614 | 0.0065 | 0.0046 | 21.248 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1387 | 0.2604 | 11.256 | 0.0201 | 0.0111 | 19.623 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2073 | 0.5904 | 3.8414 | 0.0271 | 0.0222 | 39.642 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2645 | 0.5311 | 3.399 | 0.0652 | 0.0631 | 39.632 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2199 | 0.3835 | 3.8898 | 0.0438 | 0.0343 | 30.99 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3158 | 0.7291 | 3.1768 | 0.1617 | 0.1257 | 29.083 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.207 | 0.452 | 3.0325 | 0.0268 | 0.0197 | 35.885 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2779 | 0.4819 | 3.4568 | 0.0457 | 0.041 | 35.76 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2032 | 0.6918 | 3.6623 | 0.0489 | 0.0407 | 27.887 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2252 | 0.3947 | 2.738 | 0.1007 | 0.0637 | 26.313 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1198 | 0.1269 | 5.0652 | 0.0016 | 0.0012 | 43.16 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1404 | 0.1512 | 11.185 | 0.008 | 0.0049 | 44.304 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3175 | 0.5041 | 2.5871 | 0.0749 | 0.0643 | 51.882 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2892 | 0.5067 | 3.078 | 0.0316 | 0.0209 | 52.619 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1259 | 0.1371 | 4.6467 | 0.0043 | 0.0037 | 40.77 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1487 | 0.167 | 11.584 | 0.028 | 0.0234 | 43.678 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2167 | 0.3764 | 2.7579 | 0.0258 | 0.0241 | 41.165 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2703 | 0.4734 | 2.5491 | 0.0134 | 0.0088 | 41.53 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0974 | 0.1664 | 5.7277 | 0.0033 | 0.0024 | 19.574 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0905 | 0.1804 | 11.636 | 0.0247 | 0.0182 | 15.445 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4317 | 0.9627 | 3.5943 | 0.076 | 0.0619 | 44.343 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2501 | 0.6096 | 3.4154 | 0.0319 | 0.0281 | 37.572 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0948 | 0.166 | 4.4757 | 0.0104 | 0.0077 | 19.552 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1037 | 0.213 | 20.923 | 0.0258 | 0.0228 | 18.22 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1505 | 0.6133 | 3.3655 | 0.0324 | 0.0183 | 39.859 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1879 | 0.4978 | 3.0002 | 0.0229 | 0.0164 | 34.391 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.1717 | 0.4755 | 9.9586 | 0.0433 | 0.0367 | 53.003 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 5.1791 | 6.1429 | 51.603 | 3.2613 | 2.6462 | 50.931 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 6.6247 | 8.37 | 22.636 | 7.8292 | 7.3398 | 58.409 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 5.6032 | 6.9466 | 23.493 | 6.7358 | 6.0326 | 57.079 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1022 | 0.2231 | 11.392 | 0.0235 | 0.019 | 15.473 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0944 | 0.2132 | 12.396 | 0.0135 | 0.0074 | 15.468 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1158 | 0.2368 | 9.9002 | 0.0216 | 0.0176 | 15.183 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1114 | 0.1783 | 13.125 | 0.0374 | 0.0242 | 14.172 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0995 | 0.2075 | 13.025 | 0.0186 | 0.018 | 15.631 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.088 | 0.1889 | 13.301 | 0.0186 | 0.0122 | 15.687 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0782 | 0.1684 | 10.132 | 0.008 | 0.0045 | 15.394 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0572 | 0.113 | 13.449 | 0.0256 | 0.0212 | 14.243 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0934 | 0.2045 | 20.836 | 0.0674 | 0.0668 | 18.314 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1294 | 0.2622 | 21.309 | 0.0352 | 0.0278 | 18.352 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.216 | 0.3691 | 17.252 | 0.0749 | 0.0628 | 17.975 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1438 | 0.2314 | 15.92 | 0.1173 | 0.0809 | 16.701 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1112 | 0.1786 | 7.5038 | 0.0047 | 0.0037 | 19.659 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.124 | 0.2245 | 6.3992 | 0.0046 | 0.0036 | 19.537 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0868 | 0.1471 | 5.7374 | 0.0016 | 0.0006 | 19.643 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.09 | 0.1537 | 5.4471 | 0.0069 | 0.0054 | 19.615 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1047 | 0.1723 | 5.2436 | 0.0072 | 0.0059 | 19.601 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0891 | 0.1531 | 5.0222 | 0.0022 | 0.0018 | 19.565 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1003 | 0.1764 | 4.8104 | 0.0079 | 0.0064 | 19.644 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0932 | 0.1463 | 4.438 | 0.0072 | 0.0057 | 19.64 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1702 | 0.3643 | 10.05 | 0.0113 | 0.0092 | 57.157 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1597 | 0.3475 | 8.1302 | 0.0037 | 0.0015 | 40.659 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1245 | 0.2599 | 5.6323 | 0.0067 | 0.0056 | 25.585 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.093 | 0.1553 | 4.617 | 0.0068 | 0.0051 | 18.037 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.0755 | 0.1284 | 4.4382 | 0.0016 | 0.0009 | 11.411 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0752 | 0.1123 | 4.0406 | 0.0023 | 0.0014 | 9.5359 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.1321 | 0.1321 | 4.6554 | 0.0034 | 0.0024 | 49.443 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.1307 | 0.1513 | 4.9003 | 0.0019 | 0.001 | 37.691 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.12 | 0.1721 | 4.9039 | 0.0017 | 0.001 | 25.466 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.089 | 0.1714 | 4.8272 | 0.0033 | 0.0022 | 16.646 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.0818 | 0.1733 | 4.834 | 0.0032 | 0.0022 | 12.691 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.0744 | 0.1623 | 4.9018 | 0.0025 | 0.002 | 10.692 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.0808 | 0.2104 | 4.6399 | 0.0021 | 0.0012 | 11.119 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1413 | 0.2043 | 4.7332 | 0.006 | 0.0037 | 36.564 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1135 | 0.1607 | 4.8603 | 0.0074 | 0.0053 | 30.01 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1115 | 0.1589 | 4.5888 | 0.0033 | 0.0027 | 25.987 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0894 | 0.1295 | 5.0178 | 0.0012 | 0.0009 | 23.405 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0925 | 0.1394 | 4.7031 | 0.0028 | 0.0027 | 21.927 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.085 | 0.1343 | 4.9956 | 0.0016 | 0.0019 | 20.533 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1076 | 0.1604 | 32.45 | 0.0439 | 0.0383 | 19.578 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0818 | 0.121 | 5.0811 | 0.0003 | 0.0002 | 22.329 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0981 | 0.1432 | 4.9563 | 0.0022 | 0.0017 | 22.391 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0888 | 0.1316 | 4.7896 | 0.0031 | 0.0024 | 23.314 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0957 | 0.1415 | 5.1585 | 0.0023 | 0.0015 | 25.306 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1277 | 0.188 | 5.77 | 0.0049 | 0.0043 | 31.684 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2418 | 0.3839 | 8.0268 | 0.0058 | 0.0049 | 49.952 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2602 | 0.3574 | 9.3004 | 0.0088 | 0.005 | 75.826 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0678 | 0.1586 | 3.7227 | 0.0017 | 0.0012 | 10.719 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0774 | 0.1571 | 4.1853 | 0.0091 | 0.0076 | 12.267 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1073 | 0.1842 | 12.349 | 0.0152 | 0.0132 | 23.098 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1793 | 0.2153 | 33.488 | 0.0827 | 0.0366 | 38.063 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3427 | 0.3602 | 40.446 | 0.2928 | 0.2084 | 48.099 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5527 | 1.74 | 11.178 | 0.0266 | 0.0197 | 25.543 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3789 | 1.5442 | 5.6146 | 0.027 | 0.0213 | 25.193 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9018 | 1.005 | 4.0357 | 0.0147 | 0.0116 | 25.353 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7197 | 0.8008 | 3.1547 | 0.0147 | 0.0119 | 25.499 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.363 | 0.4172 | 1.8926 | 0.0023 | 0.0018 | 25.455 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.191 | 0.2224 | 1.6934 | 0.0022 | 0.0019 | 25.4 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0921 | 0.1091 | 1.5637 | 0.0031 | 0.0023 | 25.399 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0849 | 0.1638 | 12.642 | 0.0077 | 0.0066 | 18.645 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1378 | 0.2258 | 12.948 | 0.0211 | 0.0156 | 18.871 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0963 | 0.1672 | 12.87 | 0.0168 | 0.0063 | 18.703 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1062 | 0.1752 | 13.846 | 0.0408 | 0.0344 | 18.728 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0927 | 0.1892 | 13.043 | 0.0129 | 0.0062 | 18.714 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.3283 | 1.0421 | 4.4077 | 0.0526 | 0.0501 | 31.284 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1282 | 0.5502 | 5.0986 | 0.0982 | 0.0729 | 31.909 |
