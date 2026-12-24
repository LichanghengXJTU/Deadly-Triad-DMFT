# V0232 macro and micro comparison

NGQ-DMFT uses Q = 25600 particles. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2. Each particle carries its own state into the next batch. Trace norm averages the absolute trace. Dynamic M2 uses the first action of the next batch. Crossing one describes a single multiplier. A product over dependent steps requires its joint law.

Of 104 conditions, 100 have a paired checkpoint and 4 have none. The count with exactly one checkpoint is 44. Numerical failures affected 0 conditions.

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
| All conditions | 104 | 0.2875 (100) | 1.6583 (100) | 4.3813 (100) | 0.00695 (100) | 0.00325 (100) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.6881 (16) | 1.0988 (16) | 2.5411 (16) | 0.0268 (16) | 0.01965 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.42345 (20) | 3.3439 (20) | 4.3598 (20) | 0.023 (20) | 0.00455 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.17795 (12) | 3.6086 (12) | 4.6914 (12) | 0.0084 (12) | 0 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.22615 (14) | 1.6773 (14) | 4.9441 (14) | 0.00375 (14) | 0.0003 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.3104 (12) | 1.0981 (12) | 5.7594 (12) | 0.00395 (12) | 0.0013 (12) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.5835 (12) | 1.0501 (12) | 3.8818 (12) | 0.0062 (12) | 0.00345 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.18665 (14) | 1.9827 (14) | 6.012 (14) | 0.0062 (14) | 0.00475 (14) |

## Paired measurements by condition

[Atlas](V0232_all_conditions_atlas.png) · [All observables and event times](V0232_grid_all_conditions_metrics.csv) · [Contrast panels](V0232_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1961 | 0.3861 | 5.8422 | 0.003 | 0.0023 | 28.247 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2116 | 0.393 | 5.406 | 0.006 | 0.0045 | 28.207 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1811 | 0.3965 | 4.3949 | 0.0028 | 0.0016 | 28.108 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1148 | 0.2093 | 9.035 | 0.0088 | 0.0077 | 27.336 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3669 | 0.5979 | 2.1995 | 0.014 | 0.0103 | 71.099 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8087 | 1.0725 | 3.2687 | 0.0123 | 0.01 | 71.381 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7151 | 1.2103 | 2.5831 | 0.0142 | 0.0094 | 92.559 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8523 | 1.1238 | 2.4329 | 0.0255 | 0.0199 | 98.176 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5261 | 1.0738 | 2.4991 | 0.0863 | 0.0698 | 201.89 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.6882 | 2.5582 | 3.5374 | 0.0382 | 0.0303 | 203.07 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.862 | 1.2816 | 2.0144 | 0.0662 | 0.0466 | 200.08 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1477 | 1.4733 | 1.6875 | 0.1109 | 0.1004 | 192.03 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9377 | 1.3065 | 2.498 | 0.0281 | 0.0194 | 181.99 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6611 | 1.2902 | 1.8809 | 0.0419 | 0.0299 | 182.11 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.2748 | 2.6292 | 3.3574 | 0.1009 | 0.0999 | 181.17 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6097 | 0.9695 | 1.8526 | 0.0676 | 0.0499 | 175.52 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2808 | 0.4536 | 4.1919 | 0.0065 | 0.0055 | 61.38 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4186 | 0.7213 | 1.8532 | 0.007 | 0.0043 | 65.403 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.6592 | 2.746 | 4.519 | 0.0268 | 0.0177 | 194.82 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.6695 | 1.5803 | 3.5194 | 0.065 | 0.055 | 191.63 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 500 | 3 | 11 | micro half split | 1.093 | 2.65 | 13.597 | 0.0022 | 0.0009 | 73.064 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.0524 | 3.9418 | 4.1528 | 0.0227 | 0.0172 | 100.54 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 710 | 3 | 15 | macro half split | 1.6804 | 7.0767 | 4.0293 | 0.0239 | 0.0166 | 234.91 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.8286 | 6.2678 | 11.546 | 0.0561 | 0.0526 | 220.3 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1918 | 0.3919 | 5.1292 | 0.0062 | 0.0048 | 31.392 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5963 | 1.0532 | 2.9836 | 0.0259 | 0.0223 | 77.014 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.5042 | 1.9335 | 3.1724 | 0.0352 | 0.0299 | 212.96 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.1045 | 2.0982 | 3.3387 | 0.1065 | 0.0891 | 181.94 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1043 | 2.5423 | 4.2005 | 0.0019 | 0 | 12.558 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1269 | 20.178 | 3.3359 | 0.0062 | 0 | 12.794 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 30 | 1 | 1 | micro half split | 0.0908 | 19.993 | 12.846 | 0.0197 | 0 | 10.438 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0666 | 24.523 | 7.4907 | 0.0066 | 0 | 6.7498 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 16 | 1 | 1 | micro half split | 0.2487 | 7.3836 | 4.5472 | 0.0032 | 0 | 30.949 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 11 | 1 | 1 | micro half split | 0.4283 | 59.387 | 7.7717 | 0.03 | 0 | 47.052 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 7 | 1 | 1 | macro half split | 0.3823 | 76.369 | 11.919 | 0.0446 | 0 | 43.678 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.2451 | 96.501 | 14.96 | 0.0233 | 0 | 22.944 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4094 | 0.6972 | 3.1618 | 0.0092 | 0.0045 | 82.105 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7112 | 1.1026 | 3.5012 | 0.0161 | 0.0133 | 81.367 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 70 | 1 | 2 | micro half split | 0.2442 | 3.3702 | 8.4941 | 0.0186 | 0.0037 | 17.032 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 70 | 1 | 2 | macro half split | 0.1012 | 1.4635 | 6.2001 | 0.0105 | 0.0003 | 15.732 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1993 | 3.8469 | 9.533 | 0.0056 | 0 | 12.619 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1726 | 3.1514 | 8.1769 | 0.0026 | 0 | 13.198 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.236 | 4.1332 | 5.2855 | 0.0109 | 0 | 14.522 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.091 | 1.6645 | 3.4474 | 0.0059 | 0 | 13.823 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0924 | 14.598 | 4.0973 | 0 | 0 | 12.9 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1206 | 19.77 | 5.9577 | 0.0076 | 0 | 12.853 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 20 | 1 | 1 | macro half split | 0.1833 | 26.463 | 3.8236 | 0.0065 | 0 | 12.654 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0532 | 9.0316 | 2.8194 | 0.0102 | 0 | 12.301 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2699 | 0.4099 | 9.5411 | 0.0044 | 0.0034 | 30.059 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1951 | 0.3773 | 7.6948 | 0.0028 | 0.0018 | 25.721 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2886 | 0.4893 | 5.1829 | 0.0156 | 0.0121 | 31.348 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2013 | 0.4743 | 5.1061 | 0.0035 | 0.0021 | 36.28 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2506 | 0.5413 | 4.2375 | 0.0121 | 0.0097 | 41.851 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2864 | 2.8174 | 4.5142 | 0.0043 | 0 | 16.477 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2017 | 3.114 | 3.7341 | 0.0001 | 0 | 13.909 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1296 | 3.0948 | 3.1682 | 0.003 | 0 | 12.668 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 17 | 1 | 1 | micro half split | 0.2569 | 6.8371 | 4.0786 | 0.004 | 0 | 28.925 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 42 | 1 | 1 | micro half split | 0.4701 | 11.643 | 6.7861 | 0.0059 | 0 | 21.113 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 55 | 1 | 2 | theoretical horizon | 0.1796 | 3.2184 | 4.3677 | 0.0077 | 0.0029 | 15.368 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1383 | 1.7001 | 4.7822 | 0.0014 | 0.0006 | 13.42 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1428 | 0.9641 | 8.3036 | 0.0009 | 0 | 16.975 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 50 | 1 | 1 | theoretical horizon | 0.3539 | 1.6545 | 13.267 | 0.0006 | 0 | 26.216 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.6771 | 0.6771 | 3.9644 | 0.0089 | 0.0069 | 157.45 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.3586 | 0.6698 | 3.612 | 0.0038 | 0.0026 | 46.845 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4614 | 0.7437 | 6.0207 | 0.008 | 0.0072 | 47.204 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 30 | 1 | 1 | macro half split | 0.1206 | 1.6622 | 5.6174 | 0.0002 | 0 | 12.603 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 20 | 1 | 1 | theoretical horizon | 0.1378 | 2.6571 | 9.3463 | 0.0015 | 0 | 10.177 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 10 | 1 | 1 | theoretical horizon | 0.0823 | 2.1929 | 30.893 | 0.0031 | 0 | 10.349 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.3934 | 2.1568 | 9.3689 | 0.0068 | 0 | 41.292 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 30 | 1 | 1 | theoretical horizon | 0.4576 | 2.7449 | 5.5409 | 0.0019 | 0 | 28.346 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.3029 | 0.5394 | 2.9639 | 0.0041 | 0.003 | 39.539 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1848 | 0.4156 | 5.9014 | 0.0116 | 0.0112 | 22.694 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.3179 | 0.4974 | 5.3343 | 0.0042 | 0.0038 | 32.325 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.1853 | 1.4526 | 20.237 | 0.0005 | 0 | 16.592 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2366 | 0.3825 | 3.6677 | 0.0003 | 0.0002 | 38.253 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2692 | 0.5154 | 3.6972 | 0.0019 | 0.0015 | 38.557 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2328 | 0.4825 | 3.5972 | 0.0031 | 0.0024 | 38.969 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5013 | 0.7311 | 21.919 | 0.0055 | 0.0042 | 41.373 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 60 | 1 | 2 | micro half split | 0.3351 | 1.9429 | 3.5486 | 0.004 | 0.0009 | 34.354 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 70 | 1 | 2 | micro half split | 0.7017 | 2.9185 | 6.1074 | 0.0077 | 0.0027 | 61.672 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 20 | 1 | 1 | macro half split | 0.9691 | 2.7638 | 3.9675 | 0.0054 | 0 | 98.472 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6427 | 1.1038 | 3.907 | 0.0069 | 0.0058 | 83.844 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6506 | 0.9649 | 3.8565 | 0.0089 | 0.0073 | 83.799 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6448 | 0.9964 | 4.8114 | 0.0388 | 0.0307 | 84.493 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 720 | 3 | 15 | macro half split | 0.7286 | 1.1852 | 3.5431 | 0.031 | 0.0174 | 80.27 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 60 | 1 | 2 | macro half split | 0.5243 | 2.5349 | 6.8566 | 0.0252 | 0.0068 | 46.564 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.496 | 1.9111 | 7.3631 | 0.043 | 0.0316 | 28.142 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3 | 1.5851 | 3.9467 | 0.0378 | 0.0297 | 28.057 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8701 | 1.0712 | 2.8349 | 0.0209 | 0.016 | 28.366 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6887 | 0.8178 | 2.5243 | 0.0165 | 0.0133 | 28.265 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3426 | 0.4505 | 1.3261 | 0.0064 | 0.0053 | 28.035 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2124 | 0.3755 | 1.7636 | 0.0044 | 0.0031 | 28.31 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1583 | 0.3269 | 1.7452 | 0.006 | 0.0042 | 28.556 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 30 | 1 | 1 | micro half split | 0.1294 | 3.146 | 7.6203 | 0.0036 | 0 | 12.098 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 40 | 1 | 1 | macro half split | 0.1226 | 2.9139 | 6.6083 | 0.0028 | 0 | 11.976 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1429 | 3.474 | 6.955 | 0.0014 | 0.0012 | 11.968 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1136 | 2.7163 | 5.4157 | 0.0042 | 0.0039 | 12.031 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0854 | 2.0543 | 6.6819 | 0.006 | 0.0057 | 11.878 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1609 | 4.4771 | 8.3107 | 0.0075 | 0.0015 | 15.925 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.2469 | 6.6939 | 7.7456 | 0.037 | 0.0053 | 16.804 |
