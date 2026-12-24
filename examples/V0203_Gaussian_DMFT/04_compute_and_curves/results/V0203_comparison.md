# V0203 macro and micro comparison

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
| All conditions | 104 | 0.1223 (102) | 0.19715 (102) | 4.9244 (102) | 0.0158 (102) | 0.01205 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.16825 (16) | 0.31025 (16) | 3.1898 (16) | 0.02645 (16) | 0.018 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.1958 (20) | 0.47 (20) | 4.4059 (20) | 0.0285 (20) | 0.0237 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.11625 (12) | 0.2112 (12) | 19.244 (12) | 0.0385 (12) | 0.0256 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.0994 (14) | 0.1613 (14) | 5.1909 (14) | 0.00585 (14) | 0.0044 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.109 (14) | 0.16485 (14) | 4.6786 (14) | 0.0032 (14) | 0.0025 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.11865 (12) | 0.1864 (12) | 5.9721 (12) | 0.00665 (12) | 0.0054 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.15835 (14) | 0.3205 (14) | 4.631 (14) | 0.02715 (14) | 0.0189 (14) |

## Paired measurements by condition

[Atlas](V0203_all_conditions_atlas.png) · [All observables and event times](V0203_grid_all_conditions_metrics.csv) · [Contrast panels](V0203_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1143 | 0.1685 | 5.4951 | 0.0028 | 0.0019 | 25.942 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1212 | 0.1799 | 5.6587 | 0.0021 | 0.0014 | 26.029 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0983 | 0.1406 | 3.7996 | 0.0061 | 0.0043 | 26.03 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.106 | 0.1627 | 2.4193 | 0.0082 | 0.0063 | 25.054 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1228 | 0.1863 | 18.499 | 0.021 | 0.0162 | 24.575 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1271 | 0.1991 | 18.057 | 0.0093 | 0.0053 | 24.554 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1189 | 0.1833 | 13.5 | 0.0231 | 0.0216 | 23.824 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.179 | 0.3092 | 16.813 | 0.0449 | 0.0311 | 21.918 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2125 | 0.5535 | 3.3524 | 0.0262 | 0.0185 | 34.525 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2563 | 0.4591 | 2.9831 | 0.0838 | 0.0682 | 34.557 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1632 | 0.3113 | 2.8938 | 0.0503 | 0.0418 | 26.806 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2388 | 0.466 | 2.3042 | 0.0761 | 0.0779 | 25.059 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2343 | 0.4859 | 2.8829 | 0.0267 | 0.0232 | 37.399 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2937 | 0.5153 | 3.0272 | 0.0384 | 0.0342 | 37.3 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1981 | 0.7066 | 2.7375 | 0.0272 | 0.0175 | 29.158 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1733 | 0.3637 | 2.1531 | 0.0315 | 0.0173 | 27.308 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1325 | 0.1404 | 4.6339 | 0.0024 | 0.0017 | 44.422 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1567 | 0.1678 | 22.175 | 0.019 | 0.0111 | 49.856 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2995 | 0.4578 | 2.6808 | 0.0368 | 0.0371 | 56.566 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2974 | 0.5514 | 3.2024 | 0.0323 | 0.0278 | 45.078 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1367 | 0.1491 | 4.1466 | 0.0034 | 0.0029 | 41.961 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1482 | 0.1654 | 13.471 | 0.0208 | 0.0196 | 46.19 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1889 | 0.3268 | 2.5215 | 0.0267 | 0.0261 | 45.883 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2667 | 0.4865 | 2.6513 | 0.0133 | 0.0087 | 35.496 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1025 | 0.1671 | 5.7969 | 0.004 | 0.003 | 19.905 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1105 | 0.1942 | 18.18 | 0.0233 | 0.0129 | 16.797 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3238 | 0.6964 | 2.9697 | 0.0465 | 0.0392 | 36.69 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2686 | 0.6233 | 3.0259 | 0.0303 | 0.0256 | 38.768 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.098 | 0.1614 | 4.1779 | 0.0129 | 0.0096 | 19.911 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1031 | 0.1891 | 21.87 | 0.0906 | 0.0599 | 16.758 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1714 | 0.4822 | 2.4587 | 0.0206 | 0.0122 | 34.149 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2027 | 0.5157 | 2.9503 | 0.0353 | 0.0218 | 36.141 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.4123 | 0.7178 | 37.484 | 0.4196 | 0.4546 | 53.702 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 7.0339 | 7.5541 | 43.142 | 3.5449 | 3.1081 | 38.379 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 7.0157 | 8.1882 | 14.044 | 7.8354 | 6.8846 | 52.478 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 6.0361 | 7.1905 | 21.894 | 7.661 | 6.7991 | 53.781 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.123 | 0.2536 | 19.497 | 0.0643 | 0.0425 | 16.696 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0991 | 0.2012 | 19.623 | 0.0279 | 0.0148 | 16.701 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1207 | 0.2399 | 15.832 | 0.0149 | 0.0088 | 16.319 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1174 | 0.1733 | 17.433 | 0.0306 | 0.0196 | 15.289 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1083 | 0.2212 | 21.092 | 0.0281 | 0.0173 | 16.706 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0985 | 0.1824 | 21.621 | 0.0288 | 0.0195 | 16.832 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0942 | 0.1833 | 16.724 | 0.0464 | 0.0285 | 16.425 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1151 | 0.1475 | 18.99 | 0.0295 | 0.0227 | 15.221 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0968 | 0.1924 | 21.463 | 0.0852 | 0.0726 | 16.845 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1351 | 0.2412 | 22.043 | 0.0755 | 0.0506 | 16.828 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2261 | 0.3596 | 17.699 | 0.0982 | 0.0657 | 16.394 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1525 | 0.2308 | 17.35 | 0.0588 | 0.0657 | 15.178 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1116 | 0.177 | 7.3248 | 0.0048 | 0.0039 | 19.96 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1218 | 0.2121 | 6.2908 | 0.0048 | 0.0037 | 19.928 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0905 | 0.1493 | 5.7073 | 0.0021 | 0.0012 | 19.995 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0944 | 0.1572 | 5.4424 | 0.0061 | 0.0049 | 19.955 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1044 | 0.1654 | 5.1949 | 0.0083 | 0.0067 | 19.912 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0899 | 0.1536 | 4.9261 | 0.0019 | 0.0013 | 19.925 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1078 | 0.1794 | 4.549 | 0.0084 | 0.0068 | 19.95 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0903 | 0.1399 | 4.3016 | 0.008 | 0.0062 | 19.972 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1888 | 0.3877 | 10.021 | 0.0147 | 0.0128 | 58.312 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1476 | 0.298 | 7.404 | 0.0056 | 0.0036 | 41.468 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1295 | 0.2672 | 5.1869 | 0.0066 | 0.0052 | 26.098 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0903 | 0.1456 | 4.3403 | 0.0067 | 0.005 | 18.466 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.0792 | 0.1373 | 4.2037 | 0.0013 | 0.0007 | 11.677 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0753 | 0.1095 | 3.7542 | 0.0022 | 0.0013 | 9.559 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.135 | 0.135 | 4.3405 | 0.0032 | 0.0021 | 50.911 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.1297 | 0.1487 | 4.4992 | 0.0031 | 0.002 | 38.599 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1203 | 0.1744 | 4.7128 | 0.0027 | 0.0015 | 26.011 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.0927 | 0.1703 | 4.7163 | 0.0038 | 0.0028 | 16.867 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.0962 | 0.1965 | 4.8138 | 0.0036 | 0.0026 | 12.684 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.0742 | 0.1538 | 4.7837 | 0.0032 | 0.0024 | 10.512 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.0785 | 0.1836 | 4.5502 | 0.0045 | 0.003 | 10.749 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1417 | 0.2006 | 4.5764 | 0.0065 | 0.0041 | 37.385 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1213 | 0.1667 | 4.686 | 0.0087 | 0.0063 | 30.726 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1208 | 0.1687 | 4.4097 | 0.0025 | 0.0019 | 26.665 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0933 | 0.1316 | 4.6713 | 0.0012 | 0.0007 | 24.077 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1001 | 0.1507 | 4.4156 | 0.0032 | 0.0031 | 22.521 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0862 | 0.1332 | 4.7868 | 0.0027 | 0.0024 | 21.013 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1179 | 0.163 | 50.084 | 0.0813 | 0.0726 | 20.052 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0878 | 0.1286 | 4.7507 | 0.0003 | 0.0002 | 23.083 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1042 | 0.1544 | 4.5811 | 0.0022 | 0.0017 | 23.177 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.095 | 0.1369 | 4.7187 | 0.0033 | 0.0025 | 23.955 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1016 | 0.1464 | 4.9226 | 0.0025 | 0.0015 | 25.863 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1366 | 0.2005 | 5.7168 | 0.0068 | 0.0058 | 31.939 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2427 | 0.3769 | 7.7631 | 0.0065 | 0.005 | 49.585 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2582 | 0.3517 | 8.9284 | 0.0117 | 0.0065 | 74.805 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0745 | 0.1526 | 3.4802 | 0.0031 | 0.0021 | 12.179 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.094 | 0.1723 | 6.2274 | 0.0205 | 0.0171 | 13.639 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1331 | 0.2099 | 22.327 | 0.0212 | 0.0183 | 25.478 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1817 | 0.2184 | 36.772 | 0.0498 | 0.0321 | 41.423 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.379 | 0.3966 | 36.515 | 0.089 | 0.0568 | 51.652 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5895 | 1.7835 | 10.787 | 0.0261 | 0.0192 | 26.106 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.4273 | 1.5977 | 5.4343 | 0.0282 | 0.0223 | 25.826 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9412 | 1.0518 | 3.8276 | 0.0167 | 0.013 | 25.944 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7416 | 0.8249 | 3.21 | 0.0146 | 0.0119 | 25.996 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3644 | 0.4128 | 2.2108 | 0.0025 | 0.0019 | 26.006 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.192 | 0.2224 | 1.7553 | 0.0025 | 0.0021 | 25.955 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0903 | 0.1037 | 1.4705 | 0.0038 | 0.0029 | 25.932 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1103 | 0.2024 | 20.776 | 0.0767 | 0.0505 | 20.212 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1092 | 0.1933 | 21.145 | 0.0282 | 0.0199 | 20.414 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0966 | 0.1694 | 21.17 | 0.0376 | 0.0186 | 20.125 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1247 | 0.1978 | 22.427 | 0.0802 | 0.0563 | 20.21 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1131 | 0.2282 | 22.053 | 0.0149 | 0.0097 | 20.146 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2513 | 0.7679 | 3.0775 | 0.1186 | 0.0797 | 26.987 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1118 | 0.5269 | 3.4574 | 0.108 | 0.0771 | 27.296 |
