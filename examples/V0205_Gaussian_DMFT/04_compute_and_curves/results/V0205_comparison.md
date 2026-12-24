# V0205 macro and micro comparison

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
| All conditions | 104 | 0.12005 (102) | 0.1924 (102) | 4.9231 (102) | 0.01265 (102) | 0.00815 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.17845 (16) | 0.32105 (16) | 3.8946 (16) | 0.02565 (16) | 0.01725 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.2063 (20) | 0.48535 (20) | 4.3994 (20) | 0.02735 (20) | 0.02185 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.10465 (12) | 0.20915 (12) | 11.274 (12) | 0.02545 (12) | 0.01965 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.10005 (14) | 0.1622 (14) | 5.1963 (14) | 0.006 (14) | 0.0044 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.109 (14) | 0.1644 (14) | 4.6745 (14) | 0.00335 (14) | 0.0026 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.1069 (12) | 0.17115 (12) | 5.3205 (12) | 0.00675 (12) | 0.0055 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.1562 (14) | 0.3178 (14) | 5.4602 (14) | 0.0189 (14) | 0.0124 (14) |

## Paired measurements by condition

[Atlas](V0205_all_conditions_atlas.png) · [All observables and event times](V0205_grid_all_conditions_metrics.csv) · [Contrast panels](V0205_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1144 | 0.1679 | 5.5231 | 0.0027 | 0.0018 | 25.998 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1205 | 0.1792 | 5.6564 | 0.0021 | 0.0014 | 26.087 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.098 | 0.1403 | 3.808 | 0.0061 | 0.0043 | 26.092 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1054 | 0.1617 | 2.427 | 0.0082 | 0.0063 | 25.13 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1135 | 0.1733 | 9.1012 | 0.0219 | 0.0166 | 22.893 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1057 | 0.1716 | 8.7931 | 0.0078 | 0.0043 | 22.863 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1127 | 0.1709 | 6.4442 | 0.008 | 0.005 | 22.119 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1626 | 0.2911 | 8.2855 | 0.0244 | 0.0123 | 20.34 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2023 | 0.5699 | 3.9812 | 0.0272 | 0.0214 | 37.117 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2556 | 0.4955 | 3.4932 | 0.0723 | 0.0691 | 37.122 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1943 | 0.351 | 4.2499 | 0.041 | 0.0323 | 28.884 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2894 | 0.6394 | 3.1397 | 0.1381 | 0.1108 | 27.27 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2242 | 0.4892 | 2.9512 | 0.0269 | 0.0179 | 39.344 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2931 | 0.5251 | 3.2143 | 0.0378 | 0.0351 | 39.21 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1982 | 0.7113 | 3.2877 | 0.0465 | 0.0382 | 30.701 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2405 | 0.4444 | 2.6545 | 0.0912 | 0.0564 | 28.925 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1327 | 0.1406 | 4.6266 | 0.0024 | 0.0017 | 44.428 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1389 | 0.149 | 10.436 | 0.0074 | 0.0053 | 45.422 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3134 | 0.4756 | 2.4896 | 0.0707 | 0.0612 | 58.12 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2982 | 0.5649 | 3.2548 | 0.0326 | 0.0213 | 46.371 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1371 | 0.1495 | 4.132 | 0.0034 | 0.0029 | 41.966 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1442 | 0.161 | 10.465 | 0.0286 | 0.0242 | 44.711 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2126 | 0.3534 | 2.5515 | 0.0261 | 0.0243 | 46.713 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2736 | 0.4951 | 2.6769 | 0.0129 | 0.0093 | 35.992 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1043 | 0.1713 | 5.7906 | 0.0039 | 0.0029 | 20 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0947 | 0.1783 | 9.9875 | 0.026 | 0.0191 | 16.288 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4248 | 0.8997 | 3.6313 | 0.0787 | 0.0636 | 41.219 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2676 | 0.68 | 3.1579 | 0.0261 | 0.022 | 41.458 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0988 | 0.1621 | 4.1721 | 0.0128 | 0.0096 | 20.008 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.105 | 0.2007 | 21.09 | 0.0286 | 0.0275 | 18.929 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1447 | 0.5454 | 3.2866 | 0.0342 | 0.0217 | 37.127 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2 | 0.533 | 3.0865 | 0.0216 | 0.0159 | 37.685 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.3575 | 0.6626 | 34.061 | 0.3814 | 0.4015 | 54.309 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 6.3255 | 7.1995 | 46.509 | 3.1819 | 2.5789 | 52.558 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 6.8698 | 8.4513 | 21.049 | 7.1334 | 6.6954 | 58.267 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 5.0165 | 6.5769 | 25.305 | 6.6313 | 5.9216 | 59.897 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1048 | 0.2295 | 10.049 | 0.0242 | 0.0198 | 16.272 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0937 | 0.2069 | 10.872 | 0.0158 | 0.0082 | 16.256 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1174 | 0.2418 | 9.2354 | 0.0183 | 0.0153 | 15.919 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1058 | 0.1583 | 9.5175 | 0.0541 | 0.0382 | 14.886 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1045 | 0.2114 | 11.677 | 0.0183 | 0.0181 | 16.421 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0883 | 0.1841 | 12.188 | 0.0185 | 0.0127 | 16.523 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0838 | 0.1753 | 9.5394 | 0.0083 | 0.0042 | 16.126 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0652 | 0.1116 | 10.836 | 0.0267 | 0.0195 | 14.929 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.093 | 0.1985 | 20.966 | 0.0655 | 0.065 | 19.014 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1297 | 0.2575 | 21.295 | 0.0396 | 0.0319 | 19.029 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2355 | 0.3913 | 17.443 | 0.0764 | 0.0623 | 18.595 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1384 | 0.2268 | 15.508 | 0.1222 | 0.0862 | 17.235 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1119 | 0.1781 | 7.3936 | 0.0049 | 0.0039 | 20.065 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1229 | 0.213 | 6.3252 | 0.0046 | 0.0036 | 20.021 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0904 | 0.1489 | 5.6945 | 0.0021 | 0.0012 | 20.096 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0946 | 0.1574 | 5.4208 | 0.0063 | 0.005 | 20.053 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1055 | 0.167 | 5.1872 | 0.0084 | 0.0067 | 20.005 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0911 | 0.155 | 4.9188 | 0.0021 | 0.0015 | 20.021 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1097 | 0.1826 | 4.5495 | 0.0084 | 0.0068 | 20.055 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.091 | 0.1418 | 4.282 | 0.0081 | 0.0063 | 20.075 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1851 | 0.3832 | 10.014 | 0.0136 | 0.0118 | 58.514 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1494 | 0.3022 | 7.4041 | 0.0057 | 0.0036 | 41.602 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.131 | 0.2702 | 5.2053 | 0.0066 | 0.0052 | 26.186 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0903 | 0.146 | 4.3239 | 0.0067 | 0.0049 | 18.522 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.0801 | 0.1382 | 4.2125 | 0.0013 | 0.0007 | 11.711 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0758 | 0.1096 | 3.7716 | 0.0023 | 0.0014 | 9.5896 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.1348 | 0.1348 | 4.3262 | 0.0032 | 0.0021 | 50.911 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.1298 | 0.1488 | 4.48 | 0.0031 | 0.002 | 38.618 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.12 | 0.1738 | 4.7066 | 0.0027 | 0.0016 | 26.072 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.0941 | 0.1727 | 4.6761 | 0.0038 | 0.0029 | 16.981 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.0958 | 0.1967 | 4.8292 | 0.0035 | 0.0025 | 12.859 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.0756 | 0.1586 | 4.7975 | 0.0035 | 0.0027 | 10.639 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.0815 | 0.1958 | 4.7236 | 0.0043 | 0.0029 | 10.962 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1412 | 0.1998 | 4.551 | 0.0065 | 0.0042 | 37.42 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1201 | 0.1656 | 4.6729 | 0.0088 | 0.0064 | 30.766 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1204 | 0.1683 | 4.4166 | 0.0025 | 0.0019 | 26.694 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0929 | 0.1312 | 4.664 | 0.0012 | 0.0007 | 24.099 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1 | 0.1507 | 4.4093 | 0.0031 | 0.0031 | 22.543 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0857 | 0.1326 | 4.7974 | 0.0027 | 0.0024 | 21.032 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.118 | 0.1632 | 50.034 | 0.081 | 0.0724 | 20.07 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0877 | 0.1285 | 4.7451 | 0.0003 | 0.0002 | 23.083 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1042 | 0.1544 | 4.5664 | 0.0022 | 0.0017 | 23.179 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0943 | 0.1365 | 4.7135 | 0.0034 | 0.0026 | 23.976 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1016 | 0.1469 | 4.9275 | 0.0025 | 0.0015 | 25.918 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.137 | 0.2009 | 5.7136 | 0.0067 | 0.0056 | 32.106 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2478 | 0.3834 | 7.7681 | 0.0068 | 0.0054 | 49.989 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2624 | 0.3572 | 8.9117 | 0.0119 | 0.006 | 75.582 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0694 | 0.1457 | 3.4248 | 0.0016 | 0.0012 | 10.877 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0786 | 0.1541 | 3.7085 | 0.0096 | 0.0081 | 12.907 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1096 | 0.1879 | 11.413 | 0.0151 | 0.0127 | 24.124 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1814 | 0.2174 | 25.314 | 0.0892 | 0.0408 | 39.191 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3769 | 0.3936 | 26.079 | 0.3557 | 0.261 | 48.907 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5892 | 1.7833 | 10.803 | 0.0264 | 0.0194 | 26.176 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.4272 | 1.5978 | 5.4408 | 0.0281 | 0.0223 | 25.886 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9413 | 1.0521 | 3.8158 | 0.0165 | 0.0129 | 25.998 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7414 | 0.8245 | 3.1971 | 0.0146 | 0.0119 | 26.056 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3645 | 0.4132 | 2.2185 | 0.0024 | 0.0018 | 26.07 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.192 | 0.2224 | 1.7605 | 0.0023 | 0.002 | 26.012 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0905 | 0.1043 | 1.46 | 0.0036 | 0.0027 | 25.989 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0879 | 0.1715 | 11.859 | 0.0087 | 0.005 | 19.448 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1176 | 0.1995 | 12.074 | 0.0239 | 0.0161 | 19.763 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0952 | 0.1663 | 12.15 | 0.0213 | 0.0087 | 19.536 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1077 | 0.1718 | 13.454 | 0.0277 | 0.0261 | 19.605 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.093 | 0.189 | 12.098 | 0.0125 | 0.0055 | 19.526 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2995 | 0.9382 | 4.5628 | 0.0467 | 0.0443 | 29.327 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1204 | 0.5427 | 5.4795 | 0.1012 | 0.0754 | 29.692 |
