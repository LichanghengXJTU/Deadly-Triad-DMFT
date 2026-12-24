# V0199 macro and micro comparison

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
| All conditions | 104 | 0.1196 (102) | 0.1977 (102) | 5.1263 (102) | 0.0185 (102) | 0.01185 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.15835 (16) | 0.3 (16) | 3.2689 (16) | 0.02485 (16) | 0.0193 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.18795 (20) | 0.4737 (20) | 4.8713 (20) | 0.02765 (20) | 0.02365 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.1098 (12) | 0.21375 (12) | 21.309 (12) | 0.04285 (12) | 0.0284 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.0959 (14) | 0.162 (14) | 5.3672 (14) | 0.00565 (14) | 0.00445 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.0998 (14) | 0.15915 (14) | 4.8833 (14) | 0.00305 (14) | 0.00225 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.11315 (12) | 0.1802 (12) | 6.1951 (12) | 0.00535 (12) | 0.00455 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.1569 (14) | 0.32325 (14) | 4.8263 (14) | 0.0268 (14) | 0.01795 (14) |

## Paired measurements by condition

[Atlas](V0199_all_conditions_atlas.png) · [All observables and event times](V0199_grid_all_conditions_metrics.csv) · [Contrast panels](V0199_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1104 | 0.1617 | 5.5864 | 0.002 | 0.0012 | 25.312 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1125 | 0.1672 | 5.7585 | 0.0013 | 0.0006 | 25.377 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0917 | 0.1339 | 3.9428 | 0.0061 | 0.0043 | 25.517 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0908 | 0.139 | 2.4098 | 0.007 | 0.0052 | 24.708 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1167 | 0.182 | 20.244 | 0.0194 | 0.0147 | 23.666 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1224 | 0.1948 | 20.01 | 0.0103 | 0.0066 | 23.652 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1208 | 0.1856 | 14.146 | 0.0237 | 0.0219 | 23.05 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1606 | 0.2845 | 20.932 | 0.0385 | 0.0261 | 21.291 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2099 | 0.5544 | 3.4291 | 0.0305 | 0.0216 | 36.24 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2657 | 0.4818 | 3.0372 | 0.0813 | 0.0661 | 36.265 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1753 | 0.3265 | 2.8264 | 0.0462 | 0.0389 | 28.269 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2492 | 0.5041 | 2.3952 | 0.0755 | 0.0757 | 26.339 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2024 | 0.4384 | 2.8863 | 0.0237 | 0.0204 | 34.473 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2842 | 0.4807 | 3.1086 | 0.0437 | 0.039 | 34.373 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1904 | 0.676 | 2.8081 | 0.0302 | 0.0182 | 26.773 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1561 | 0.3155 | 2.2153 | 0.026 | 0.0153 | 25.117 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1199 | 0.127 | 5.0758 | 0.0016 | 0.0012 | 43.153 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1588 | 0.1707 | 22.852 | 0.0176 | 0.0103 | 48.972 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2933 | 0.4741 | 2.7916 | 0.037 | 0.0371 | 50.051 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2889 | 0.498 | 3.068 | 0.0318 | 0.0267 | 51.532 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1261 | 0.1373 | 4.6669 | 0.0043 | 0.0037 | 40.765 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1515 | 0.1702 | 14.519 | 0.0198 | 0.0189 | 45.23 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1929 | 0.3483 | 2.72 | 0.0263 | 0.0258 | 40.191 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2712 | 0.4733 | 2.5437 | 0.0136 | 0.0089 | 41.112 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0964 | 0.1628 | 5.7449 | 0.0034 | 0.0025 | 19.476 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1049 | 0.1948 | 20.236 | 0.0255 | 0.0146 | 15.985 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3282 | 0.7217 | 3.0373 | 0.0439 | 0.0377 | 38.501 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.248 | 0.5655 | 3.0649 | 0.029 | 0.0242 | 35.616 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0946 | 0.1659 | 4.4739 | 0.0103 | 0.0076 | 19.452 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.105 | 0.2044 | 21.736 | 0.084 | 0.0544 | 15.936 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1855 | 0.5324 | 2.6431 | 0.0209 | 0.0136 | 35.917 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1904 | 0.4866 | 2.8309 | 0.0373 | 0.0231 | 33.284 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.1724 | 0.4767 | 9.3318 | 0.0374 | 0.0342 | 52.374 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 6.2054 | 6.7758 | 47.456 | 3.8401 | 3.2805 | 36.067 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 6.4151 | 7.5983 | 16.674 | 7.6012 | 6.6792 | 52.097 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 6.5336 | 7.5735 | 18.957 | 7.698 | 6.775 | 51.933 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1143 | 0.2423 | 20.783 | 0.0689 | 0.0456 | 15.921 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1011 | 0.2072 | 21.277 | 0.028 | 0.0149 | 15.938 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1193 | 0.2338 | 16.495 | 0.0202 | 0.0128 | 15.606 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1189 | 0.1893 | 21.419 | 0.0244 | 0.0154 | 14.599 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1053 | 0.2203 | 22.221 | 0.0285 | 0.018 | 15.931 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0943 | 0.1818 | 22.694 | 0.0323 | 0.0214 | 16.014 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0871 | 0.1742 | 16.945 | 0.0534 | 0.0344 | 15.71 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0994 | 0.1404 | 21.347 | 0.0258 | 0.0224 | 14.552 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.096 | 0.1959 | 21.342 | 0.0825 | 0.0705 | 16.033 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1331 | 0.2409 | 22.006 | 0.0755 | 0.0498 | 16.042 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2065 | 0.3314 | 17.18 | 0.0814 | 0.0584 | 15.666 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1474 | 0.2216 | 16.32 | 0.0615 | 0.0693 | 14.543 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1095 | 0.1761 | 7.4575 | 0.0046 | 0.0037 | 19.55 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1238 | 0.2245 | 6.392 | 0.0047 | 0.0037 | 19.441 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0871 | 0.1478 | 5.7388 | 0.0016 | 0.0006 | 19.538 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0902 | 0.1539 | 5.4444 | 0.0068 | 0.0053 | 19.513 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.103 | 0.1701 | 5.29 | 0.0072 | 0.0059 | 19.506 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0876 | 0.1515 | 5.0467 | 0.002 | 0.0016 | 19.465 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0996 | 0.1742 | 4.8404 | 0.0078 | 0.0063 | 19.535 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0922 | 0.1441 | 4.4627 | 0.0072 | 0.0056 | 19.534 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1703 | 0.3653 | 10.074 | 0.0119 | 0.0096 | 56.948 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1575 | 0.3433 | 8.16 | 0.0035 | 0.0014 | 40.521 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1229 | 0.2567 | 5.6262 | 0.0066 | 0.0055 | 25.494 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0921 | 0.1539 | 4.6448 | 0.0069 | 0.0052 | 17.979 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.0746 | 0.1277 | 4.4745 | 0.0015 | 0.0009 | 11.376 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0747 | 0.1122 | 4.0517 | 0.0022 | 0.0013 | 9.5019 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.1323 | 0.1323 | 4.6814 | 0.0034 | 0.0024 | 49.443 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.1307 | 0.1513 | 4.9216 | 0.0019 | 0.001 | 37.671 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1191 | 0.1715 | 4.9395 | 0.0018 | 0.001 | 25.403 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.0902 | 0.1715 | 4.8483 | 0.0033 | 0.0022 | 16.529 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.0819 | 0.1726 | 4.8871 | 0.0033 | 0.0023 | 12.513 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.0737 | 0.1578 | 4.9648 | 0.0021 | 0.0016 | 10.552 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.0783 | 0.1981 | 4.5354 | 0.0023 | 0.0014 | 10.884 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1418 | 0.2052 | 4.7583 | 0.0059 | 0.0036 | 36.528 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1136 | 0.1607 | 4.8794 | 0.0072 | 0.0052 | 29.969 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1115 | 0.1588 | 4.5969 | 0.0034 | 0.0027 | 25.957 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0892 | 0.1293 | 5.0141 | 0.0012 | 0.0009 | 23.382 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0927 | 0.1395 | 4.7029 | 0.0028 | 0.0027 | 21.904 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.085 | 0.1343 | 4.9915 | 0.0016 | 0.0018 | 20.513 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1069 | 0.1595 | 32.409 | 0.0439 | 0.0382 | 19.56 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0818 | 0.121 | 5.078 | 0.0003 | 0.0002 | 22.329 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.098 | 0.1431 | 4.955 | 0.0022 | 0.0018 | 22.389 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0886 | 0.1311 | 4.8187 | 0.003 | 0.0023 | 23.292 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.095 | 0.1404 | 5.1746 | 0.0023 | 0.0015 | 25.248 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1283 | 0.189 | 5.8053 | 0.0051 | 0.0045 | 31.513 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2408 | 0.3814 | 8.0222 | 0.0056 | 0.0046 | 49.542 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.256 | 0.3518 | 9.2941 | 0.0087 | 0.0055 | 75.041 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.072 | 0.1645 | 3.669 | 0.0032 | 0.0022 | 12.098 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0886 | 0.1714 | 6.5849 | 0.0201 | 0.0167 | 13.038 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1287 | 0.2039 | 23.299 | 0.0205 | 0.0179 | 24.532 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1727 | 0.2097 | 42.938 | 0.0672 | 0.0414 | 40.455 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3593 | 0.3779 | 47.934 | 0.0752 | 0.0505 | 51.081 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5523 | 1.7395 | 11.191 | 0.0266 | 0.0196 | 25.469 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3787 | 1.5438 | 5.6239 | 0.027 | 0.0213 | 25.13 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9016 | 1.0047 | 4.0288 | 0.0147 | 0.0117 | 25.296 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7198 | 0.801 | 3.151 | 0.0148 | 0.012 | 25.437 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3628 | 0.4167 | 1.881 | 0.0024 | 0.0019 | 25.389 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1909 | 0.2223 | 1.6964 | 0.0023 | 0.002 | 25.34 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0918 | 0.1085 | 1.5749 | 0.0032 | 0.0024 | 25.34 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1081 | 0.1973 | 20.765 | 0.0898 | 0.0607 | 19.448 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.117 | 0.2075 | 21.602 | 0.0307 | 0.0219 | 19.558 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.094 | 0.1668 | 21.488 | 0.0304 | 0.0163 | 19.323 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1229 | 0.2017 | 22.427 | 0.0889 | 0.06 | 19.366 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1115 | 0.2298 | 22.774 | 0.0194 | 0.0115 | 19.367 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2654 | 0.8135 | 3.0048 | 0.1258 | 0.0838 | 28.236 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1149 | 0.5262 | 3.3849 | 0.0961 | 0.0696 | 28.756 |
