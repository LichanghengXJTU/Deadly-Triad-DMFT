# V0208 macro and micro comparison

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
| All conditions | 104 | 0.12455 (102) | 0.21705 (102) | 4.3841 (102) | 0.0152 (102) | 0.0111 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.1513 (16) | 0.2631 (16) | 2.9535 (16) | 0.03395 (16) | 0.01555 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.18175 (20) | 0.4427 (20) | 3.8331 (20) | 0.03775 (20) | 0.0244 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.1232 (12) | 0.2162 (12) | 3.2308 (12) | 0.04805 (12) | 0.03095 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.09605 (14) | 0.16265 (14) | 5.3781 (14) | 0.0055 (14) | 0.00435 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.1006 (14) | 0.16135 (14) | 4.9047 (14) | 0.0033 (14) | 0.00245 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.1113 (12) | 0.20475 (12) | 4.8827 (12) | 0.0065 (12) | 0.0054 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.1713 (14) | 0.3542 (14) | 2.9714 (14) | 0.0244 (14) | 0.01595 (14) |

## Paired measurements by condition

[Atlas](V0208_all_conditions_atlas.png) · [All observables and event times](V0208_grid_all_conditions_metrics.csv) · [Contrast panels](V0208_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.115 | 0.1711 | 5.6924 | 0.0026 | 0.0018 | 25.547 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1125 | 0.1674 | 5.8229 | 0.0017 | 0.0011 | 25.595 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0943 | 0.1372 | 3.9953 | 0.0058 | 0.0041 | 25.731 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.094 | 0.1449 | 2.4172 | 0.0072 | 0.0051 | 25.023 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1488 | 0.2366 | 3.0495 | 0.0375 | 0.018 | 20.535 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1465 | 0.2511 | 3.1445 | 0.0122 | 0.0051 | 20.603 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1538 | 0.2713 | 2.1543 | 0.0373 | 0.034 | 20.297 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1185 | 0.2359 | 2.2392 | 0.0489 | 0.0112 | 18.821 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.233 | 0.5368 | 3.422 | 0.0454 | 0.0315 | 36.431 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2618 | 0.4548 | 2.8574 | 0.0915 | 0.0783 | 36.461 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2044 | 0.3417 | 2.343 | 0.0568 | 0.042 | 28.299 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2534 | 0.4659 | 2.2952 | 0.0873 | 0.077 | 26.094 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1682 | 0.3964 | 3.2419 | 0.0144 | 0.0099 | 31.969 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.229 | 0.3861 | 3.0894 | 0.0391 | 0.0371 | 31.908 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1822 | 0.634 | 1.5115 | 0.0306 | 0.0269 | 24.606 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1237 | 0.2549 | 2.1241 | 0.0189 | 0.0131 | 23.112 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1229 | 0.13 | 5.1315 | 0.0018 | 0.0013 | 43.452 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1757 | 0.2018 | 3.2505 | 0.0447 | 0.0229 | 49.957 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3059 | 0.4784 | 2.5636 | 0.056 | 0.0514 | 57.235 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2639 | 0.4434 | 2.9916 | 0.0215 | 0.0203 | 52.41 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1241 | 0.1353 | 4.6229 | 0.0032 | 0.0028 | 41.032 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1572 | 0.1809 | 9.3338 | 0.0519 | 0.042 | 44.88 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2124 | 0.3698 | 2.7642 | 0.0279 | 0.0259 | 45.05 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2551 | 0.4538 | 2.4567 | 0.0096 | 0.0063 | 41.083 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0944 | 0.154 | 5.9425 | 0.003 | 0.0023 | 19.737 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1299 | 0.2397 | 2.995 | 0.043 | 0.0218 | 17.831 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3151 | 0.6869 | 3.0698 | 0.0846 | 0.061 | 38.132 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2198 | 0.4757 | 3.0329 | 0.0218 | 0.0195 | 32.836 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0985 | 0.1741 | 4.4158 | 0.0069 | 0.0047 | 19.697 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1232 | 0.2308 | 16.522 | 0.0413 | 0.0318 | 21.445 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1863 | 0.4876 | 2.9194 | 0.0342 | 0.0274 | 36.195 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1714 | 0.442 | 3.1502 | 0.0217 | 0.0194 | 30.824 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.1772 | 0.4885 | 15.335 | 0.0616 | 0.051 | 53.608 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 3.9649 | 4.4311 | 44.713 | 2.9825 | 2.3084 | 64.826 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 5.147 | 6.2023 | 13.417 | 8.0017 | 7.405 | 51.516 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 3.7702 | 4.6462 | 9.7931 | 6.5962 | 5.769 | 43.885 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.147 | 0.2958 | 3.4144 | 0.0321 | 0.0237 | 17.25 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1457 | 0.2665 | 3.1364 | 0.036 | 0.018 | 17.245 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1129 | 0.2142 | 2.5603 | 0.0515 | 0.0268 | 15.766 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1052 | 0.1735 | 2.0941 | 0.0364 | 0.0221 | 15.184 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1334 | 0.2627 | 3.1806 | 0.0326 | 0.0196 | 16.682 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1149 | 0.2164 | 3.281 | 0.0446 | 0.0292 | 16.705 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0979 | 0.182 | 2.4553 | 0.1039 | 0.0711 | 15.694 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.071 | 0.1244 | 1.7568 | 0.0815 | 0.0509 | 14.778 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1146 | 0.216 | 16.194 | 0.0432 | 0.056 | 21.521 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1315 | 0.2395 | 16.737 | 0.0736 | 0.0496 | 21.555 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2104 | 0.3045 | 15.798 | 0.0573 | 0.0489 | 20.999 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1592 | 0.2066 | 14.557 | 0.0608 | 0.0327 | 19.693 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1082 | 0.1742 | 7.5009 | 0.0031 | 0.0024 | 19.786 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.125 | 0.2324 | 6.5453 | 0.0056 | 0.0043 | 19.693 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.089 | 0.1527 | 5.8281 | 0.0024 | 0.0015 | 19.78 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0908 | 0.1556 | 5.4289 | 0.0056 | 0.0044 | 19.764 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1037 | 0.1711 | 5.3273 | 0.0092 | 0.0073 | 19.777 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0885 | 0.1527 | 5.0172 | 0.0021 | 0.0013 | 19.714 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0985 | 0.1697 | 4.7643 | 0.0054 | 0.0044 | 19.772 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0936 | 0.1425 | 4.3525 | 0.0083 | 0.0064 | 19.772 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.178 | 0.3805 | 10.011 | 0.0125 | 0.0094 | 57.502 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1614 | 0.3502 | 8.1839 | 0.0026 | 0.002 | 40.981 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1222 | 0.2506 | 5.689 | 0.0056 | 0.0047 | 25.762 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0904 | 0.1538 | 4.648 | 0.0096 | 0.0073 | 18.173 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.0753 | 0.1279 | 4.4661 | 0.0016 | 0.001 | 11.509 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0738 | 0.114 | 3.9545 | 0.0018 | 0.001 | 9.5525 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.1355 | 0.1355 | 4.7825 | 0.0035 | 0.0026 | 49.925 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.1312 | 0.152 | 4.8659 | 0.0023 | 0.0015 | 38.002 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1211 | 0.1759 | 4.9887 | 0.0055 | 0.0043 | 25.612 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.0904 | 0.1719 | 4.9039 | 0.0031 | 0.0018 | 16.776 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.0838 | 0.1712 | 4.9658 | 0.0036 | 0.0023 | 12.855 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.0729 | 0.1583 | 4.9171 | 0.0015 | 0.0008 | 10.636 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.0768 | 0.2104 | 4.6239 | 0.0031 | 0.0022 | 11.02 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1503 | 0.2176 | 4.7792 | 0.0053 | 0.0031 | 37.062 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1168 | 0.1641 | 4.9054 | 0.0047 | 0.0032 | 30.239 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1129 | 0.1598 | 4.6561 | 0.0035 | 0.0029 | 26.171 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0901 | 0.1309 | 4.9352 | 0.0011 | 0.0006 | 23.56 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0914 | 0.1374 | 4.785 | 0.0031 | 0.003 | 22.056 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0863 | 0.1368 | 5.0676 | 0.0017 | 0.0018 | 20.657 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1098 | 0.1629 | 40.935 | 0.0515 | 0.0449 | 19.69 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0825 | 0.1215 | 5.0766 | 0.0001 | 0.0001 | 22.484 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0974 | 0.1417 | 4.9051 | 0.0029 | 0.0023 | 22.54 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0891 | 0.1311 | 4.8604 | 0.0027 | 0.002 | 23.479 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0952 | 0.139 | 5.1955 | 0.002 | 0.0013 | 25.485 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1294 | 0.191 | 5.8542 | 0.0066 | 0.0055 | 31.826 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2438 | 0.3815 | 7.7646 | 0.0064 | 0.0053 | 50.045 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2539 | 0.3429 | 8.7644 | 0.0102 | 0.0064 | 74.783 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0869 | 0.2164 | 2.9453 | 0.0023 | 0.0017 | 14.715 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1026 | 0.2165 | 4.117 | 0.0243 | 0.0198 | 14.736 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.12 | 0.2063 | 3.2432 | 0.0314 | 0.0235 | 21.934 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.155 | 0.2032 | 3.7686 | 0.1794 | 0.1094 | 38.672 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2417 | 0.2729 | 4.0692 | 0.2906 | 0.1394 | 52.537 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5426 | 1.7299 | 11.094 | 0.0217 | 0.0158 | 25.629 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3827 | 1.5467 | 5.6126 | 0.0271 | 0.0212 | 25.324 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9016 | 1.0032 | 3.9599 | 0.016 | 0.0122 | 25.516 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.723 | 0.8045 | 2.966 | 0.0136 | 0.011 | 25.662 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.363 | 0.4169 | 1.8121 | 0.0041 | 0.0034 | 25.589 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.191 | 0.2222 | 1.8481 | 0.0049 | 0.0041 | 25.564 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0915 | 0.1079 | 1.6408 | 0.0042 | 0.0033 | 25.569 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1159 | 0.2249 | 2.8573 | 0.0602 | 0.0439 | 18.887 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1189 | 0.2292 | 2.9768 | 0.0633 | 0.034 | 18.913 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1187 | 0.2087 | 3.1996 | 0.0371 | 0.0161 | 18.568 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1123 | 0.2218 | 3.2773 | 0.0529 | 0.037 | 18.682 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1299 | 0.2915 | 3.6354 | 0.0134 | 0.0075 | 18.713 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.3007 | 0.8567 | 2.0216 | 0.0715 | 0.0402 | 27.982 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1516 | 0.4721 | 2.2042 | 0.1132 | 0.0928 | 28.559 |
