# V0206 macro and micro comparison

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
| All conditions | 104 | 0.07915 (102) | 0.2015 (102) | 5.0334 (102) | 0.01915 (102) | 0.0117 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.09905 (16) | 0.3278 (16) | 3.3443 (16) | 0.0248 (16) | 0.01995 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.1001 (20) | 0.4785 (20) | 4.4001 (20) | 0.0289 (20) | 0.02605 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.0827 (12) | 0.20865 (12) | 18.999 (12) | 0.0293 (12) | 0.0207 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.0695 (14) | 0.16455 (14) | 5.1797 (14) | 0.005 (14) | 0.0039 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.0716 (14) | 0.17325 (14) | 4.6818 (14) | 0.00335 (14) | 0.00245 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.07235 (12) | 0.1912 (12) | 5.9793 (12) | 0.00685 (12) | 0.0051 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.11865 (14) | 0.32505 (14) | 4.4742 (14) | 0.02655 (14) | 0.01775 (14) |

## Paired measurements by condition

[Atlas](V0206_all_conditions_atlas.png) · [All observables and event times](V0206_grid_all_conditions_metrics.csv) · [Contrast panels](V0206_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0675 | 0.1707 | 5.5128 | 0.0034 | 0.0025 | 9.5418 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0694 | 0.1811 | 5.6381 | 0.0025 | 0.0018 | 9.5623 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0603 | 0.1431 | 3.8881 | 0.006 | 0.0042 | 9.1931 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.055 | 0.1654 | 2.4437 | 0.0087 | 0.0067 | 7.9673 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0895 | 0.1971 | 18.456 | 0.0216 | 0.0163 | 11.385 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0816 | 0.198 | 18.054 | 0.0102 | 0.0048 | 11.416 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0816 | 0.1903 | 13.29 | 0.0225 | 0.0207 | 10.309 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0987 | 0.3068 | 16.506 | 0.0421 | 0.0293 | 9.77 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1158 | 0.5805 | 3.453 | 0.0351 | 0.0254 | 17.943 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1527 | 0.4892 | 3.1728 | 0.0826 | 0.0668 | 17.9 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1157 | 0.3488 | 3.0669 | 0.0468 | 0.0366 | 13.641 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1441 | 0.5455 | 2.3903 | 0.0767 | 0.0771 | 14.725 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1079 | 0.5507 | 3.0555 | 0.0245 | 0.0212 | 16.816 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1348 | 0.5556 | 3.2356 | 0.0395 | 0.0347 | 16.858 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1117 | 0.7494 | 2.9154 | 0.0251 | 0.0144 | 14.027 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0994 | 0.3916 | 2.3023 | 0.0401 | 0.0192 | 13.885 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.055 | 0.1406 | 4.6293 | 0.0022 | 0.0015 | 9.1361 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0679 | 0.1626 | 22.076 | 0.0178 | 0.0117 | 10.657 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1471 | 0.4656 | 2.6974 | 0.0389 | 0.0391 | 15.101 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1079 | 0.5571 | 3.2209 | 0.0327 | 0.0282 | 14.85 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0555 | 0.1497 | 4.1596 | 0.0034 | 0.0028 | 8.8068 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0596 | 0.1642 | 13.537 | 0.0242 | 0.0223 | 9.9897 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.076 | 0.3326 | 2.5418 | 0.0266 | 0.0259 | 13.269 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0923 | 0.4914 | 2.7234 | 0.0133 | 0.0088 | 12.645 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0753 | 0.1725 | 5.7752 | 0.0055 | 0.0044 | 9.9185 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0846 | 0.1971 | 18.158 | 0.0208 | 0.011 | 12.022 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1859 | 0.795 | 3.2082 | 0.042 | 0.0352 | 18.757 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1274 | 0.679 | 3.3145 | 0.0312 | 0.0262 | 17.792 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0692 | 0.1671 | 4.1708 | 0.0119 | 0.0089 | 10.133 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.081 | 0.1949 | 21.813 | 0.0907 | 0.0608 | 11.881 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1092 | 0.5374 | 2.8284 | 0.0222 | 0.0121 | 16.78 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1195 | 0.6315 | 3.2298 | 0.0439 | 0.0276 | 16.454 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 499 | 2 | 10 | micro half split | 0.4738 | 1.4391 | 27.822 | 1.1795 | 0.3299 | 23.761 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 285 | 2 | 6 | micro half split | 1.2204 | 2.7633 | 34.431 | 0.5785 | 0.47 | 32.532 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 3.1177 | 4.7083 | 22.141 | 2.8566 | 2.3699 | 60.217 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 2.6726 | 4.415 | 29.48 | 0.8869 | 0.5835 | 63.804 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0928 | 0.263 | 19.438 | 0.0624 | 0.041 | 11.971 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0775 | 0.2115 | 19.595 | 0.0288 | 0.0151 | 11.966 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.082 | 0.2354 | 15.566 | 0.0246 | 0.0165 | 10.982 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0957 | 0.1719 | 17.107 | 0.0298 | 0.0194 | 10.527 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.086 | 0.2357 | 20.93 | 0.027 | 0.0171 | 11.993 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0766 | 0.1926 | 21.575 | 0.0237 | 0.016 | 11.997 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0732 | 0.1891 | 16.397 | 0.0205 | 0.0093 | 11.085 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0605 | 0.11 | 18.559 | 0.0284 | 0.022 | 10.545 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0805 | 0.2058 | 21.315 | 0.089 | 0.0749 | 11.938 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1127 | 0.2509 | 21.808 | 0.0662 | 0.0446 | 11.907 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1441 | 0.3184 | 17.301 | 0.108 | 0.0753 | 11.417 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0834 | 0.1883 | 17.273 | 0.0535 | 0.0574 | 10.962 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0783 | 0.1788 | 7.4338 | 0.0048 | 0.0038 | 9.783 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.08 | 0.2168 | 6.2664 | 0.0047 | 0.0036 | 9.8484 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0633 | 0.1528 | 5.6743 | 0.0019 | 0.001 | 9.9116 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0656 | 0.1607 | 5.384 | 0.0052 | 0.004 | 9.9583 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0763 | 0.1684 | 5.1424 | 0.0086 | 0.0069 | 9.9898 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0624 | 0.1593 | 4.8964 | 0.0016 | 0.0009 | 10.038 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0761 | 0.1829 | 4.5593 | 0.0073 | 0.0057 | 10.09 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0686 | 0.1444 | 4.3204 | 0.0083 | 0.0064 | 10.156 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1045 | 0.3955 | 10.089 | 0.0159 | 0.0117 | 14.202 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.0862 | 0.3208 | 7.3971 | 0.0046 | 0.0029 | 10.85 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.0704 | 0.2703 | 5.2169 | 0.0072 | 0.0057 | 10.358 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0644 | 0.1495 | 4.369 | 0.0065 | 0.0048 | 9.5399 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.0462 | 0.1393 | 4.2383 | 0.0013 | 0.0007 | 6.7921 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0414 | 0.1176 | 3.8538 | 0.0021 | 0.0012 | 4.7889 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.0606 | 0.1371 | 4.338 | 0.0031 | 0.0019 | 9.7222 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.0746 | 0.1507 | 4.4738 | 0.0033 | 0.0021 | 9.6825 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0734 | 0.1762 | 4.6745 | 0.0033 | 0.0021 | 9.6896 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.0655 | 0.1722 | 4.7011 | 0.0039 | 0.0028 | 9.7041 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.0768 | 0.2 | 4.83 | 0.0034 | 0.0024 | 9.8347 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.066 | 0.1622 | 4.6931 | 0.0036 | 0.0027 | 10.078 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.0762 | 0.2052 | 4.5392 | 0.0036 | 0.0022 | 10.449 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0752 | 0.2108 | 4.3751 | 0.0076 | 0.0049 | 12.958 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0712 | 0.1743 | 4.705 | 0.0084 | 0.0061 | 10.656 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.072 | 0.1763 | 4.4558 | 0.0031 | 0.0025 | 9.2759 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0561 | 0.1321 | 4.689 | 0.0012 | 0.0007 | 8.4747 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0562 | 0.1554 | 4.6305 | 0.0032 | 0.0032 | 8.321 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0531 | 0.1485 | 9.4342 | 0.0027 | 0.0023 | 8.973 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.113 | 0.2834 | 89.848 | 0.0893 | 0.0801 | 12.093 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.053 | 0.1315 | 4.7983 | 0.0002 | 0.0002 | 8.2689 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0607 | 0.1558 | 4.6126 | 0.0023 | 0.0017 | 8.3765 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0587 | 0.1388 | 4.7108 | 0.0035 | 0.0026 | 8.8682 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0623 | 0.1477 | 4.9243 | 0.0025 | 0.0015 | 9.666 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.08 | 0.2037 | 5.726 | 0.0062 | 0.0052 | 11.498 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1175 | 0.3778 | 7.7631 | 0.0075 | 0.0057 | 15.473 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1581 | 0.3537 | 8.9679 | 0.0103 | 0.005 | 20.36 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0443 | 0.1563 | 3.5461 | 0.0031 | 0.0022 | 5.7008 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0667 | 0.1794 | 6.2326 | 0.0209 | 0.0174 | 9.0595 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.078 | 0.2037 | 22.154 | 0.0216 | 0.0189 | 11.19 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1061 | 0.203 | 36.666 | 0.0521 | 0.0315 | 13.415 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3474 | 0.4397 | 36.418 | 0.0884 | 0.0877 | 19.341 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3715 | 1.7834 | 10.304 | 0.0255 | 0.0187 | 9.4061 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.2349 | 1.5978 | 5.2193 | 0.0276 | 0.0219 | 9.3795 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8162 | 1.0527 | 3.7291 | 0.0159 | 0.0123 | 9.523 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6467 | 0.8251 | 3.0832 | 0.0141 | 0.0114 | 9.5544 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.312 | 0.4141 | 2.1791 | 0.002 | 0.0015 | 9.5623 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1604 | 0.2231 | 1.7177 | 0.0024 | 0.002 | 9.5587 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0764 | 0.1054 | 1.4795 | 0.004 | 0.003 | 9.5639 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1 | 0.2336 | 20.579 | 0.063 | 0.0415 | 11.081 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0768 | 0.1958 | 21.109 | 0.0291 | 0.0212 | 11.361 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.072 | 0.1769 | 21.065 | 0.0331 | 0.0168 | 11.508 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0918 | 0.1981 | 22.266 | 0.0797 | 0.0558 | 11.612 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0757 | 0.236 | 22.058 | 0.0226 | 0.0139 | 11.667 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1373 | 0.7783 | 3.083 | 0.1076 | 0.073 | 14.287 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0741 | 0.5568 | 3.391 | 0.1013 | 0.0714 | 14.58 |
