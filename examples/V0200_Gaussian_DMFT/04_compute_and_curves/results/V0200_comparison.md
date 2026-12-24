# V0200 macro and micro comparison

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
| All conditions | 104 | 0.1238 (102) | 0.20365 (102) | 5.1958 (102) | 0.01695 (102) | 0.01215 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.14605 (16) | 0.2781 (16) | 3.6818 (16) | 0.0293 (16) | 0.0254 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.18095 (20) | 0.45345 (20) | 4.9371 (20) | 0.0275 (20) | 0.02285 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.1137 (12) | 0.2183 (12) | 22.047 (12) | 0.05055 (12) | 0.0381 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.0953 (14) | 0.1621 (14) | 5.4204 (14) | 0.00545 (14) | 0.0043 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.10045 (14) | 0.1605 (14) | 4.96 (14) | 0.0033 (14) | 0.0025 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.1127 (12) | 0.1834 (12) | 6.431 (12) | 0.0066 (12) | 0.0054 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.1657 (14) | 0.3319 (14) | 5.2215 (14) | 0.02615 (14) | 0.01855 (14) |

## Paired measurements by condition

[Atlas](V0200_all_conditions_atlas.png) · [All observables and event times](V0200_grid_all_conditions_metrics.csv) · [Contrast panels](V0200_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1156 | 0.1721 | 5.6663 | 0.0026 | 0.0018 | 25.413 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1133 | 0.1689 | 5.8292 | 0.0017 | 0.001 | 25.462 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0945 | 0.1377 | 3.9779 | 0.0057 | 0.004 | 25.584 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0961 | 0.1489 | 2.4194 | 0.0073 | 0.0052 | 24.83 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1211 | 0.182 | 21 | 0.0351 | 0.0278 | 24.099 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1272 | 0.204 | 20.603 | 0.0177 | 0.012 | 24.112 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1315 | 0.2034 | 16.489 | 0.0292 | 0.0272 | 23.524 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1616 | 0.2869 | 24.681 | 0.0497 | 0.0342 | 21.74 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2289 | 0.5821 | 3.5616 | 0.0398 | 0.0279 | 38.859 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2846 | 0.5163 | 3.0231 | 0.1076 | 0.0856 | 38.861 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.211 | 0.3641 | 3.8021 | 0.0568 | 0.0389 | 30.381 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2595 | 0.5325 | 2.8595 | 0.0859 | 0.0763 | 28.466 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1606 | 0.3891 | 3.102 | 0.015 | 0.0103 | 32.356 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2503 | 0.4345 | 3.0462 | 0.0466 | 0.0412 | 32.295 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1858 | 0.6699 | 1.9708 | 0.0294 | 0.0236 | 25.147 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1251 | 0.2693 | 2.2349 | 0.0209 | 0.0127 | 23.446 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1232 | 0.1304 | 5.161 | 0.0018 | 0.0013 | 43.437 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1652 | 0.1773 | 24.274 | 0.0208 | 0.0124 | 49.564 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3217 | 0.5123 | 2.7074 | 0.0388 | 0.0404 | 52.481 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2607 | 0.4521 | 2.9695 | 0.0279 | 0.0246 | 49.375 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1244 | 0.1356 | 4.7132 | 0.0032 | 0.0028 | 41.012 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1579 | 0.177 | 15.389 | 0.0205 | 0.0207 | 45.682 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2132 | 0.3778 | 2.8063 | 0.0278 | 0.0258 | 41.987 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2566 | 0.4548 | 2.4306 | 0.0097 | 0.006 | 39.596 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0947 | 0.1542 | 5.961 | 0.0031 | 0.0023 | 19.522 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1085 | 0.1987 | 20.478 | 0.0371 | 0.0223 | 16.358 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3864 | 0.806 | 3.2672 | 0.0642 | 0.0538 | 41.36 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2199 | 0.5171 | 3.0654 | 0.0272 | 0.0234 | 33.3 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0971 | 0.1703 | 4.5376 | 0.0068 | 0.0047 | 19.49 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1086 | 0.2111 | 22.849 | 0.0963 | 0.066 | 16.284 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1843 | 0.5807 | 3.1413 | 0.0247 | 0.0178 | 38.466 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1707 | 0.4572 | 3.0624 | 0.0171 | 0.0155 | 31.32 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.1776 | 0.4906 | 11.674 | 0.0472 | 0.0384 | 52.477 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 6.4397 | 7.0308 | 47.839 | 3.6876 | 3.2257 | 37.06 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 7.4098 | 8.6272 | 20.262 | 8.1275 | 7.3039 | 56.778 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 5.4104 | 6.3745 | 16.599 | 7.5016 | 6.3935 | 49.714 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1263 | 0.264 | 21.798 | 0.0572 | 0.0382 | 16.288 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1104 | 0.2101 | 21.702 | 0.027 | 0.016 | 16.328 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1127 | 0.2265 | 18.585 | 0.0327 | 0.024 | 15.943 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1147 | 0.1758 | 25.161 | 0.0486 | 0.0338 | 15.041 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1052 | 0.2303 | 22.854 | 0.05 | 0.0315 | 16.301 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0988 | 0.1889 | 23.057 | 0.0168 | 0.0087 | 16.402 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0957 | 0.1771 | 19.513 | 0.0959 | 0.0696 | 16.057 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1258 | 0.1674 | 25.197 | 0.0437 | 0.038 | 14.944 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1039 | 0.2044 | 22.295 | 0.0729 | 0.0629 | 16.416 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1361 | 0.2424 | 22.953 | 0.094 | 0.0618 | 16.423 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2573 | 0.3813 | 19.59 | 0.0511 | 0.0394 | 16.046 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1734 | 0.2421 | 20.187 | 0.0713 | 0.0762 | 14.959 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1072 | 0.1721 | 7.4602 | 0.0031 | 0.0024 | 19.562 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1223 | 0.2255 | 6.514 | 0.0056 | 0.0043 | 19.494 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0882 | 0.1511 | 5.8618 | 0.0024 | 0.0014 | 19.57 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0907 | 0.1552 | 5.476 | 0.0056 | 0.0043 | 19.547 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1035 | 0.1698 | 5.3648 | 0.0092 | 0.0073 | 19.557 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0881 | 0.1522 | 5.0897 | 0.0021 | 0.0013 | 19.504 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0985 | 0.169 | 4.854 | 0.0054 | 0.0044 | 19.549 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0921 | 0.1408 | 4.4855 | 0.0084 | 0.0065 | 19.555 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.179 | 0.3814 | 10.052 | 0.0125 | 0.0094 | 57.005 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1563 | 0.3364 | 8.1475 | 0.0026 | 0.0019 | 40.616 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1221 | 0.2502 | 5.7152 | 0.0055 | 0.0047 | 25.536 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0892 | 0.1503 | 4.7092 | 0.0096 | 0.0073 | 18.03 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.0759 | 0.1296 | 4.5415 | 0.0016 | 0.001 | 11.415 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0738 | 0.1134 | 4.0424 | 0.0018 | 0.001 | 9.4918 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.1356 | 0.1356 | 4.8301 | 0.0035 | 0.0027 | 49.925 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.1303 | 0.1509 | 4.9128 | 0.0023 | 0.0015 | 37.949 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1202 | 0.1753 | 5.0344 | 0.0055 | 0.0043 | 25.471 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.0886 | 0.1678 | 5.0148 | 0.0031 | 0.0018 | 16.505 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.0843 | 0.1743 | 5.1011 | 0.0036 | 0.0023 | 12.445 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.0721 | 0.1541 | 5.0499 | 0.0016 | 0.0008 | 10.446 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.0746 | 0.1889 | 4.6899 | 0.003 | 0.0021 | 10.716 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1497 | 0.2165 | 4.8576 | 0.0054 | 0.0032 | 37.012 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1167 | 0.1638 | 4.9655 | 0.0047 | 0.0032 | 30.166 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1129 | 0.16 | 4.7036 | 0.0035 | 0.0029 | 26.085 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0901 | 0.1306 | 4.9545 | 0.0011 | 0.0007 | 23.466 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0917 | 0.138 | 4.8085 | 0.0031 | 0.003 | 21.945 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0859 | 0.1359 | 5.0968 | 0.0017 | 0.0018 | 20.532 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1092 | 0.161 | 41.413 | 0.0522 | 0.0455 | 19.559 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0829 | 0.1221 | 5.104 | 0.0001 | 0.0001 | 22.329 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0981 | 0.1431 | 4.9277 | 0.0029 | 0.0023 | 22.392 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0889 | 0.1305 | 4.9092 | 0.0027 | 0.002 | 23.319 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0949 | 0.1387 | 5.2306 | 0.002 | 0.0014 | 25.346 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1296 | 0.192 | 5.8759 | 0.0067 | 0.0055 | 31.72 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2431 | 0.3806 | 7.805 | 0.0065 | 0.0053 | 49.974 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2529 | 0.3418 | 8.784 | 0.01 | 0.0064 | 74.741 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.075 | 0.1696 | 3.4877 | 0.0026 | 0.0018 | 12.292 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0917 | 0.1748 | 6.9862 | 0.0225 | 0.0188 | 13.271 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1273 | 0.2011 | 24.367 | 0.0217 | 0.0145 | 24.974 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.194 | 0.2313 | 43.022 | 0.0688 | 0.0462 | 41.168 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3272 | 0.3458 | 47.785 | 0.0704 | 0.0553 | 51.958 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5419 | 1.7285 | 11.133 | 0.0216 | 0.0157 | 25.493 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3839 | 1.5484 | 5.6246 | 0.0271 | 0.0212 | 25.206 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9029 | 1.0052 | 3.9351 | 0.016 | 0.0123 | 25.384 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7234 | 0.8051 | 2.9721 | 0.0135 | 0.0109 | 25.512 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3617 | 0.4142 | 1.8133 | 0.004 | 0.0034 | 25.447 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1908 | 0.2219 | 1.8512 | 0.0048 | 0.0041 | 25.425 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0907 | 0.1062 | 1.6395 | 0.0042 | 0.0033 | 25.425 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1067 | 0.1998 | 21.96 | 0.0936 | 0.0593 | 19.914 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1208 | 0.2134 | 22.636 | 0.0326 | 0.0233 | 19.982 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1031 | 0.1778 | 22.893 | 0.0427 | 0.0201 | 19.69 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1264 | 0.2039 | 23.549 | 0.0943 | 0.0636 | 19.777 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1164 | 0.2496 | 23.076 | 0.0252 | 0.017 | 19.749 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2789 | 0.8491 | 4.0736 | 0.1665 | 0.112 | 30.104 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1406 | 0.5535 | 4.8184 | 0.1524 | 0.1111 | 30.752 |
