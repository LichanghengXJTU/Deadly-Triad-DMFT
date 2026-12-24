# V0212 macro and micro comparison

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
| All conditions | 104 | 0.08585 (102) | 0.21655 (102) | 4.1441 (102) | 0.01575 (102) | 0.01115 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.0892 (16) | 0.2827 (16) | 3.6955 (16) | 0.02695 (16) | 0.02335 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.10115 (20) | 0.45545 (20) | 4.4951 (20) | 0.02715 (20) | 0.0229 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.08715 (12) | 0.2256 (12) | 17.143 (12) | 0.05065 (12) | 0.03695 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.07225 (14) | 0.16975 (14) | 3.9138 (14) | 0.00555 (14) | 0.0043 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.0721 (14) | 0.17485 (14) | 3.4822 (14) | 0.00325 (14) | 0.00245 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.07045 (12) | 0.18915 (12) | 4.8944 (12) | 0.0065 (12) | 0.00535 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.1219 (14) | 0.3347 (14) | 4.1622 (14) | 0.0246 (14) | 0.01885 (14) |

## Paired measurements by condition

[Atlas](V0212_all_conditions_atlas.png) · [All observables and event times](V0212_grid_all_conditions_metrics.csv) · [Contrast panels](V0212_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0714 | 0.1773 | 4.7548 | 0.0026 | 0.0018 | 9.6462 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0682 | 0.1723 | 4.7613 | 0.0017 | 0.001 | 9.6782 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0596 | 0.1424 | 3.7146 | 0.0057 | 0.004 | 9.3417 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0574 | 0.1566 | 2.1832 | 0.0073 | 0.0052 | 8.0668 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0896 | 0.1923 | 19.543 | 0.0335 | 0.0265 | 11.585 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0821 | 0.2034 | 19.189 | 0.012 | 0.0074 | 11.63 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0951 | 0.2138 | 14.564 | 0.0257 | 0.0241 | 10.75 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0876 | 0.281 | 22.772 | 0.0568 | 0.0392 | 10.221 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1146 | 0.6146 | 3.6763 | 0.0399 | 0.0279 | 19.099 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1572 | 0.5479 | 3.1804 | 0.1082 | 0.0862 | 19.074 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1368 | 0.4037 | 3.873 | 0.0608 | 0.0412 | 15.286 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1306 | 0.6159 | 2.7213 | 0.0873 | 0.076 | 16.03 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0888 | 0.4508 | 3.2616 | 0.015 | 0.0103 | 15.736 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1265 | 0.4599 | 3.1764 | 0.0471 | 0.0417 | 15.793 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1103 | 0.7075 | 2.1039 | 0.0282 | 0.0226 | 12.597 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0704 | 0.2844 | 2.1695 | 0.0223 | 0.0127 | 12.632 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0549 | 0.1308 | 4.6664 | 0.0018 | 0.0013 | 9.0121 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0676 | 0.1667 | 22.831 | 0.0197 | 0.013 | 10.645 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1542 | 0.5244 | 2.6877 | 0.0386 | 0.0403 | 16.277 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1016 | 0.4554 | 2.9628 | 0.0278 | 0.0246 | 13.745 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0542 | 0.1379 | 4.5005 | 0.0032 | 0.0028 | 8.6834 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.063 | 0.1761 | 13.192 | 0.0232 | 0.023 | 9.9582 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0816 | 0.3847 | 2.9176 | 0.0277 | 0.0257 | 13.724 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0967 | 0.4555 | 2.4289 | 0.0097 | 0.006 | 12.102 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0824 | 0.1716 | 4.4897 | 0.003 | 0.0023 | 10.187 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0857 | 0.2051 | 18.402 | 0.0313 | 0.0178 | 12.445 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1863 | 0.8897 | 3.3554 | 0.0644 | 0.0539 | 20.061 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1162 | 0.5597 | 3.307 | 0.0266 | 0.0228 | 16.574 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0673 | 0.1775 | 2.6848 | 0.0069 | 0.0047 | 10.656 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1007 | 0.2335 | 13.678 | 0.0907 | 0.0623 | 12.631 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1103 | 0.6466 | 3.5846 | 0.0253 | 0.0178 | 18.138 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1039 | 0.534 | 3.3188 | 0.0168 | 0.0154 | 15.569 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 646 | 3 | 13 | micro half split | 0.4616 | 1.1141 | 16.545 | 0.0575 | 0.0758 | 34.517 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 543 | 3 | 11 | micro half split | 3.4988 | 4.6579 | 20.478 | 3.3494 | 2.9115 | 57.018 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 619 | 3 | 13 | micro half split | 2.7844 | 5.7402 | 17.832 | 7.2948 | 6.5984 | 81.554 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 440 | 2 | 9 | micro half split | 1.1639 | 4.7113 | 5.573 | 1.6889 | 1.4464 | 55.722 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0963 | 0.2739 | 18.799 | 0.0632 | 0.0423 | 12.471 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0858 | 0.2168 | 18.918 | 0.025 | 0.0144 | 12.454 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0842 | 0.2291 | 15.511 | 0.0357 | 0.0264 | 11.739 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0862 | 0.168 | 21.918 | 0.0457 | 0.0316 | 11.412 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0879 | 0.2512 | 18.607 | 0.0417 | 0.026 | 12.53 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0982 | 0.2221 | 18.628 | 0.0175 | 0.009 | 12.539 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0856 | 0.1913 | 15.68 | 0.0808 | 0.0581 | 11.939 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0864 | 0.1478 | 21.102 | 0.0301 | 0.0284 | 11.576 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0805 | 0.2107 | 13.554 | 0.0701 | 0.0612 | 12.695 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1214 | 0.2588 | 13.965 | 0.0924 | 0.0602 | 12.657 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1859 | 0.3485 | 13.139 | 0.0703 | 0.0563 | 12.462 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1396 | 0.233 | 14.292 | 0.0556 | 0.0627 | 12.656 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0767 | 0.1749 | 7.349 | 0.0031 | 0.0025 | 9.8197 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0782 | 0.2311 | 5.6198 | 0.0056 | 0.0043 | 10.012 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.062 | 0.1563 | 4.4238 | 0.0023 | 0.0013 | 10.17 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0683 | 0.1649 | 3.9509 | 0.0056 | 0.0043 | 10.256 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0754 | 0.1737 | 3.6939 | 0.0092 | 0.0073 | 10.335 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0691 | 0.1658 | 3.3046 | 0.0021 | 0.0013 | 10.433 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0949 | 0.199 | 3.4577 | 0.0055 | 0.0045 | 10.549 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0746 | 0.1485 | 2.5705 | 0.0084 | 0.0066 | 10.669 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1149 | 0.408 | 9.5226 | 0.0121 | 0.009 | 13.865 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1112 | 0.384 | 4.2025 | 0.0026 | 0.0019 | 12.531 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.0699 | 0.2544 | 3.14 | 0.0056 | 0.0047 | 11.095 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.064 | 0.1561 | 3.2382 | 0.0097 | 0.0074 | 9.867 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.0453 | 0.131 | 3.9563 | 0.0016 | 0.001 | 6.8262 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0422 | 0.1253 | 3.8767 | 0.0018 | 0.001 | 4.8217 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.0597 | 0.1381 | 3.3762 | 0.0035 | 0.0026 | 9.845 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.0747 | 0.1548 | 3.4882 | 0.0023 | 0.0015 | 9.8179 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0859 | 0.1894 | 3.5155 | 0.0055 | 0.0043 | 9.8841 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.0735 | 0.1813 | 3.5105 | 0.0031 | 0.0018 | 10.025 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.0707 | 0.1817 | 3.4762 | 0.0036 | 0.0023 | 10.32 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.0656 | 0.1647 | 3.2119 | 0.0016 | 0.0008 | 10.933 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1118 | 0.2521 | 2.4903 | 0.003 | 0.0021 | 11.74 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.078 | 0.2278 | 2.3652 | 0.0054 | 0.0032 | 14.274 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0661 | 0.171 | 3.1597 | 0.0047 | 0.0032 | 11.332 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0771 | 0.1787 | 3.4709 | 0.0034 | 0.0029 | 9.4464 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0524 | 0.1312 | 4.8019 | 0.0011 | 0.0007 | 8.3386 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0527 | 0.1431 | 4.7476 | 0.003 | 0.003 | 8.0899 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0519 | 0.1514 | 9.2322 | 0.0017 | 0.0018 | 8.932 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1859 | 0.3667 | 105.49 | 0.0524 | 0.0458 | 12.65 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0517 | 0.126 | 3.2962 | 0.0001 | 0.0001 | 8.4587 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0617 | 0.1459 | 3.3597 | 0.0029 | 0.0023 | 8.5737 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0564 | 0.1346 | 3.5355 | 0.0027 | 0.002 | 9.0502 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0591 | 0.1409 | 3.7452 | 0.002 | 0.0014 | 9.8405 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0781 | 0.1974 | 4.0858 | 0.0066 | 0.0054 | 11.675 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1243 | 0.3903 | 5.7031 | 0.0064 | 0.0053 | 15.736 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1573 | 0.3468 | 7.4857 | 0.0103 | 0.0064 | 20.782 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.044 | 0.1737 | 3.522 | 0.0026 | 0.0018 | 5.731 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0628 | 0.1809 | 6.7583 | 0.0224 | 0.0188 | 9.1233 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0813 | 0.2 | 21.066 | 0.0155 | 0.0114 | 11.504 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1128 | 0.2074 | 37.762 | 0.0772 | 0.0456 | 13.226 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2802 | 0.3723 | 43.619 | 0.1118 | 0.0999 | 18.275 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3359 | 1.7274 | 7.4558 | 0.0216 | 0.0157 | 9.4836 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.2024 | 1.5485 | 3.9123 | 0.027 | 0.0212 | 9.4844 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7873 | 1.0046 | 3.0211 | 0.016 | 0.0122 | 9.6135 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.633 | 0.8057 | 2.3693 | 0.0135 | 0.0109 | 9.6826 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3076 | 0.4154 | 1.4581 | 0.0041 | 0.0034 | 9.6691 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1596 | 0.2228 | 1.5709 | 0.0049 | 0.0042 | 9.6708 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0758 | 0.1082 | 1.4985 | 0.0042 | 0.0032 | 9.6708 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1 | 0.2343 | 17.165 | 0.0662 | 0.0397 | 11.727 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0872 | 0.2163 | 18.126 | 0.0311 | 0.0213 | 11.891 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0835 | 0.1902 | 18.405 | 0.049 | 0.0242 | 12.012 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1141 | 0.2255 | 18.953 | 0.1001 | 0.0683 | 12.109 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0727 | 0.254 | 18.215 | 0.0222 | 0.0165 | 12.168 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1297 | 0.8455 | 3.9139 | 0.1619 | 0.1094 | 15.349 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0901 | 0.5897 | 4.4104 | 0.1415 | 0.1037 | 15.898 |
