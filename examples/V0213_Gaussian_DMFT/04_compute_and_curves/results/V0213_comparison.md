# V0213 macro and micro comparison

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
| All conditions | 104 | 0.0785 (102) | 0.20135 (102) | 4.181 (102) | 0.01125 (102) | 0.0078 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.0956 (16) | 0.33705 (16) | 3.8273 (16) | 0.026 (16) | 0.0215 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.0953 (20) | 0.4921 (20) | 4.3519 (20) | 0.026 (20) | 0.0217 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.08325 (12) | 0.21925 (12) | 10.329 (12) | 0.027 (12) | 0.0196 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.0731 (14) | 0.1717 (14) | 3.8818 (14) | 0.0058 (14) | 0.00445 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.0712 (14) | 0.17495 (14) | 3.4035 (14) | 0.003 (14) | 0.00225 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.06305 (12) | 0.1763 (12) | 4.0861 (12) | 0.0053 (12) | 0.0046 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.1311 (14) | 0.3223 (14) | 4.4095 (14) | 0.0149 (14) | 0.01175 (14) |

## Paired measurements by condition

[Atlas](V0213_all_conditions_atlas.png) · [All observables and event times](V0213_grid_all_conditions_metrics.csv) · [Contrast panels](V0213_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0706 | 0.1656 | 4.6723 | 0.002 | 0.0012 | 9.646 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0685 | 0.1705 | 4.709 | 0.0013 | 0.0006 | 9.6885 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0571 | 0.1377 | 3.7086 | 0.0061 | 0.0043 | 9.3741 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0554 | 0.1449 | 2.1769 | 0.0069 | 0.0052 | 8.1641 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0763 | 0.1784 | 9.6154 | 0.0266 | 0.0219 | 9.875 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.067 | 0.1704 | 9.458 | 0.0091 | 0.0056 | 9.8895 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0885 | 0.185 | 6.0763 | 0.0093 | 0.0061 | 8.9891 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0684 | 0.2553 | 10.54 | 0.0162 | 0.0089 | 8.4654 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1027 | 0.624 | 3.9147 | 0.0348 | 0.0293 | 19.153 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1419 | 0.5584 | 3.5132 | 0.0753 | 0.0662 | 19.122 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1363 | 0.4188 | 3.8867 | 0.0431 | 0.0317 | 15.532 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1793 | 0.8106 | 3.0008 | 0.1419 | 0.1351 | 16.435 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1102 | 0.5048 | 3.1787 | 0.0254 | 0.0211 | 18.28 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1385 | 0.4984 | 3.5401 | 0.0662 | 0.0523 | 18.325 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1165 | 0.7215 | 3.7679 | 0.0408 | 0.0355 | 14.84 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1449 | 0.4238 | 2.5478 | 0.1331 | 0.1105 | 15.521 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0516 | 0.1274 | 4.6394 | 0.0016 | 0.0012 | 8.9696 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0601 | 0.1488 | 10.672 | 0.0093 | 0.0051 | 9.1403 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1502 | 0.5142 | 2.5876 | 0.0684 | 0.0638 | 15.907 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1087 | 0.511 | 3.0955 | 0.0256 | 0.0198 | 15.696 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0553 | 0.1391 | 4.4415 | 0.0043 | 0.0037 | 8.6412 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0579 | 0.1664 | 9.7046 | 0.0262 | 0.0215 | 9.346 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0851 | 0.3836 | 2.8384 | 0.0258 | 0.0239 | 13.179 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0989 | 0.4732 | 2.5456 | 0.014 | 0.0085 | 13.11 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0819 | 0.1844 | 4.2623 | 0.0033 | 0.0023 | 10.233 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0709 | 0.1891 | 10.283 | 0.0216 | 0.0169 | 10.769 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2002 | 1.0174 | 3.6418 | 0.0841 | 0.0724 | 20.548 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1314 | 0.6457 | 3.5929 | 0.0599 | 0.041 | 19.293 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0649 | 0.1724 | 2.6949 | 0.0104 | 0.0077 | 10.715 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0839 | 0.2244 | 11.933 | 0.034 | 0.0258 | 12.464 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0917 | 0.6761 | 3.8383 | 0.0377 | 0.0219 | 17.905 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1104 | 0.5663 | 3.2544 | 0.0205 | 0.0148 | 16.999 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 845 | 4 | 17 | micro half split | 0.9836 | 1.4588 | 27.519 | 0.1654 | 0.0571 | 36.321 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 280 | 2 | 6 | micro half split | 1.7609 | 4.4538 | 16.754 | 2.2716 | 1.6996 | 43.566 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 487 | 2 | 10 | micro half split | 0.8843 | 6.2223 | 11.067 | 3.7321 | 3.4151 | 68.099 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 423 | 2 | 9 | micro half split | 1.4679 | 5.7577 | 7.9338 | 3.3627 | 2.8975 | 64.001 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0702 | 0.2266 | 9.1671 | 0.0235 | 0.0208 | 10.835 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0677 | 0.2202 | 10.002 | 0.0219 | 0.0113 | 10.835 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0837 | 0.2373 | 8.0286 | 0.0123 | 0.0127 | 10.138 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0856 | 0.1741 | 10.962 | 0.0305 | 0.0184 | 9.8054 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.086 | 0.2299 | 9.3863 | 0.0169 | 0.0153 | 10.988 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0828 | 0.2183 | 9.3798 | 0.013 | 0.0079 | 11 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0566 | 0.172 | 7.7443 | 0.0085 | 0.0029 | 10.391 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0482 | 0.1239 | 10.655 | 0.049 | 0.031 | 10.068 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0692 | 0.2114 | 12.121 | 0.0574 | 0.0447 | 12.519 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0979 | 0.2663 | 12.155 | 0.0361 | 0.023 | 12.499 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1549 | 0.3515 | 11.73 | 0.0834 | 0.0707 | 12.299 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0899 | 0.2053 | 10.941 | 0.0481 | 0.0347 | 12.23 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.079 | 0.181 | 7.3751 | 0.0048 | 0.0038 | 9.863 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0809 | 0.2301 | 5.4854 | 0.0046 | 0.0036 | 10.061 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0611 | 0.1518 | 4.2795 | 0.0016 | 0.0006 | 10.22 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0683 | 0.1636 | 3.9482 | 0.0069 | 0.0054 | 10.302 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0773 | 0.1775 | 3.6685 | 0.0073 | 0.0059 | 10.38 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0694 | 0.1659 | 3.3205 | 0.0022 | 0.0018 | 10.49 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0967 | 0.2086 | 3.5398 | 0.008 | 0.0065 | 10.597 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0756 | 0.1556 | 2.5119 | 0.0072 | 0.0057 | 10.724 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1117 | 0.3934 | 9.6568 | 0.0107 | 0.0085 | 13.896 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1134 | 0.3964 | 4.1706 | 0.0037 | 0.0015 | 12.514 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.0706 | 0.2653 | 3.199 | 0.0068 | 0.0056 | 11.116 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0668 | 0.1607 | 3.1845 | 0.0068 | 0.0051 | 9.8806 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.0453 | 0.1299 | 3.8894 | 0.0016 | 0.0009 | 6.8379 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0431 | 0.1241 | 3.8741 | 0.0023 | 0.0014 | 4.8329 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.0575 | 0.1349 | 3.3152 | 0.0034 | 0.0024 | 9.7825 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.0749 | 0.155 | 3.5063 | 0.0019 | 0.001 | 9.7904 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0893 | 0.1875 | 3.4009 | 0.0017 | 0.001 | 9.8949 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.0727 | 0.1844 | 3.4061 | 0.0033 | 0.0022 | 10.096 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.0697 | 0.1824 | 3.369 | 0.0033 | 0.0023 | 10.479 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.0673 | 0.1725 | 3.1 | 0.0025 | 0.002 | 11.224 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1203 | 0.2752 | 2.6695 | 0.002 | 0.0011 | 12.184 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0746 | 0.2161 | 2.3527 | 0.0062 | 0.0038 | 14.218 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0622 | 0.1668 | 3.1673 | 0.0074 | 0.0053 | 11.307 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0755 | 0.1774 | 3.4425 | 0.0033 | 0.0026 | 9.4258 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.052 | 0.13 | 4.7957 | 0.0012 | 0.0009 | 8.3331 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0531 | 0.1446 | 4.5574 | 0.0027 | 0.0027 | 8.0914 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0515 | 0.1498 | 9.1332 | 0.0016 | 0.0019 | 8.9421 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1842 | 0.3658 | 107.65 | 0.0445 | 0.0388 | 12.621 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0505 | 0.1248 | 3.2842 | 0.0003 | 0.0002 | 8.4608 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0617 | 0.1459 | 3.3532 | 0.0022 | 0.0017 | 8.5832 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0561 | 0.1362 | 3.4894 | 0.0031 | 0.0024 | 9.0547 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0576 | 0.143 | 3.7171 | 0.0024 | 0.0015 | 9.84 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0775 | 0.1928 | 3.969 | 0.0048 | 0.0043 | 11.686 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.121 | 0.3913 | 5.5928 | 0.0058 | 0.0049 | 15.606 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1622 | 0.3628 | 7.5594 | 0.0088 | 0.005 | 20.434 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0396 | 0.1631 | 3.7389 | 0.0017 | 0.0012 | 4.8805 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.053 | 0.1659 | 4.2033 | 0.0096 | 0.0079 | 8.0136 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0644 | 0.1867 | 10.267 | 0.0169 | 0.0147 | 10.046 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1057 | 0.197 | 27.921 | 0.0422 | 0.0358 | 11.448 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2606 | 0.3485 | 36.566 | 0.1723 | 0.1383 | 17.956 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.346 | 1.7388 | 7.4228 | 0.0266 | 0.0197 | 9.5108 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1971 | 1.5442 | 3.868 | 0.0269 | 0.0213 | 9.4911 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7857 | 1.0044 | 3.1532 | 0.0146 | 0.0116 | 9.6261 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6302 | 0.8017 | 2.4457 | 0.0146 | 0.0119 | 9.6936 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3078 | 0.4184 | 1.5598 | 0.0023 | 0.0018 | 9.6841 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1596 | 0.2233 | 1.4514 | 0.0023 | 0.0019 | 9.6752 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0761 | 0.111 | 1.4432 | 0.003 | 0.0023 | 9.6762 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0597 | 0.1746 | 9.2727 | 0.0152 | 0.0106 | 10.002 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1026 | 0.2262 | 9.189 | 0.025 | 0.0191 | 10.414 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0739 | 0.1752 | 9.3209 | 0.0142 | 0.0064 | 10.562 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0927 | 0.1928 | 10.042 | 0.041 | 0.035 | 10.687 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0633 | 0.1974 | 9.1678 | 0.0118 | 0.0048 | 10.726 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.163 | 1.0293 | 4.1913 | 0.0584 | 0.0318 | 15.465 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.078 | 0.5805 | 4.6278 | 0.133 | 0.0765 | 16.269 |
