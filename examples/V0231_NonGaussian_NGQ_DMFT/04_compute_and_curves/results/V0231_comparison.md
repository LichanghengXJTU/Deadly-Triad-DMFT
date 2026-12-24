# V0231 macro and micro comparison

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
| All conditions | 104 | 0.26525 (100) | 1.5324 (100) | 4.2248 (100) | 0.0068 (100) | 0.0024 (100) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.61185 (16) | 1.0204 (16) | 2.6573 (16) | 0.031 (16) | 0.02165 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.37635 (20) | 3.5351 (20) | 4.4031 (20) | 0.01155 (20) | 0.00305 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.172 (12) | 3.2757 (12) | 5.2121 (12) | 0.0057 (12) | 0 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.22295 (14) | 1.5572 (14) | 4.3761 (14) | 0.00325 (14) | 0.0002 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.2985 (12) | 1.146 (12) | 5.6621 (12) | 0.00275 (12) | 0.0006 (12) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.54095 (12) | 0.979 (12) | 3.9896 (12) | 0.00555 (12) | 0.0033 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.17215 (14) | 2.041 (14) | 6.5563 (14) | 0.00885 (14) | 0.0034 (14) |

## Paired measurements by condition

[Atlas](V0231_all_conditions_atlas.png) · [All observables and event times](V0231_grid_all_conditions_metrics.csv) · [Contrast panels](V0231_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1969 | 0.383 | 5.7998 | 0.002 | 0.0013 | 28.465 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2089 | 0.3958 | 5.3355 | 0.0043 | 0.0032 | 28.363 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1749 | 0.3731 | 4.2685 | 0.0024 | 0.0009 | 28.316 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1144 | 0.219 | 3.255 | 0.0084 | 0.0071 | 27.623 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.352 | 0.7391 | 2.2754 | 0.0179 | 0.0108 | 71.95 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7992 | 1.0815 | 3.2038 | 0.0227 | 0.0175 | 72.368 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7537 | 1.2761 | 2.5925 | 0.0419 | 0.0301 | 93.401 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9106 | 1.1737 | 2.5582 | 0.0555 | 0.0413 | 98.936 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.47 | 0.8869 | 2.2293 | 0.083 | 0.0612 | 201.28 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.6782 | 2.5148 | 3.1939 | 0.0318 | 0.0231 | 201.77 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7631 | 1.1064 | 1.5327 | 0.0788 | 0.0607 | 199.48 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.0777 | 1.4031 | 1.6539 | 0.0829 | 0.072 | 191.21 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.0611 | 1.3653 | 2.7221 | 0.0221 | 0.0188 | 180.93 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4639 | 0.9593 | 2.0322 | 0.0302 | 0.0202 | 181.58 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3117 | 2.6165 | 3.2452 | 0.1022 | 0.0979 | 180.47 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4259 | 0.7211 | 1.0292 | 0.0668 | 0.0595 | 174.63 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2885 | 0.4639 | 4.4881 | 0.0049 | 0.0039 | 63.201 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4642 | 0.9349 | 1.9756 | 0.014 | 0.0108 | 66.56 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.6397 | 2.7935 | 4.1536 | 0.0315 | 0.0189 | 194.63 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.6239 | 1.4017 | 2.9135 | 0.0559 | 0.049 | 190.44 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 410 | 2 | 9 | micro half split | 0.9422 | 3.3714 | 4.5561 | 0.0019 | 0.0008 | 53.164 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.99 | 3.6989 | 11.006 | 0.0242 | 0.0153 | 101.91 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 640 | 3 | 13 | macro half split | 1.5099 | 7.0973 | 4.318 | 0.0243 | 0.0181 | 237.84 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.58 | 5.42 | 9.3061 | 0.0503 | 0.0462 | 216.69 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1959 | 0.3945 | 5.1142 | 0.0036 | 0.0022 | 30.851 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6223 | 1.1031 | 3.1294 | 0.0387 | 0.0282 | 77.766 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.1269 | 1.4824 | 2.8348 | 0.0721 | 0.0489 | 211.25 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.0499 | 1.8611 | 2.7781 | 0.0589 | 0.0501 | 181.27 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0975 | 2.0364 | 2.8952 | 0.0013 | 0 | 12.546 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 30 | 1 | 1 | micro half split | 0.068 | 12.662 | 3.5113 | 0.0022 | 0 | 8.2917 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 30 | 1 | 1 | micro half split | 0.0535 | 13.903 | 11.06 | 0.0068 | 0 | 6.3272 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.037 | 14.416 | 5.1267 | 0.0042 | 0 | 4.3577 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 17 | 1 | 1 | micro half split | 0.2296 | 6.3698 | 3.9386 | 0.0025 | 0 | 28.118 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 12 | 1 | 1 | micro half split | 0.1884 | 87.492 | 6.1026 | 0.0119 | 0 | 21.276 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 15 | 1 | 1 | micro half split | 0.1443 | 84.563 | 10.068 | 0.0112 | 0 | 16.934 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.1246 | 74.562 | 12.524 | 0.0022 | 0 | 11.553 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4576 | 0.7877 | 3.0258 | 0.0302 | 0.0222 | 82.844 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6858 | 1.1028 | 3.4613 | 0.0493 | 0.034 | 82.411 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 70 | 1 | 2 | micro half split | 0.2388 | 3.2979 | 6.8884 | 0.0137 | 0.0056 | 16.75 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 80 | 1 | 2 | macro half split | 0.1052 | 1.524 | 5.2165 | 0.0085 | 0.0007 | 15.588 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2087 | 4.0349 | 9.5506 | 0.0055 | 0 | 12.257 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1782 | 3.2535 | 7.5079 | 0.0014 | 0 | 12.75 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1658 | 2.9141 | 5.2077 | 0.0011 | 0 | 14.231 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0713 | 1.3063 | 3.201 | 0.0059 | 0 | 13.361 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0671 | 12.692 | 4.0861 | 0.0018 | 0 | 8.3707 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 30 | 1 | 1 | macro half split | 0.0624 | 11.456 | 7.6078 | 0.0025 | 0 | 8.2464 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1783 | 31.042 | 5.837 | 0.0068 | 0 | 8.0996 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0236 | 4.1487 | 3.283 | 0.0019 | 0 | 7.961 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2719 | 0.4121 | 9.5921 | 0.0029 | 0.0017 | 30.034 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1977 | 0.3856 | 7.626 | 0.0037 | 0.0024 | 25.706 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2815 | 0.4767 | 5.1975 | 0.0114 | 0.0087 | 30.783 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1957 | 0.4423 | 4.7805 | 0.0025 | 0.0012 | 35.545 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2577 | 0.5457 | 3.6408 | 0.0123 | 0.0095 | 41.086 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.363 | 3.449 | 4.8455 | 0.0074 | 0 | 16.531 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2111 | 3.0825 | 3.4791 | 0.0021 | 0 | 13.825 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1157 | 2.4085 | 3.6473 | 0.0023 | 0 | 12.615 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 17 | 1 | 1 | micro half split | 0.2348 | 5.7977 | 3.3692 | 0.004 | 0 | 28.076 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 42 | 1 | 1 | macro half split | 0.3716 | 8.1901 | 3.7648 | 0.0036 | 0 | 21.06 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 55 | 1 | 2 | theoretical horizon | 0.2096 | 3.5148 | 3.5924 | 0.0075 | 0.0024 | 15.324 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1237 | 1.4737 | 3.9718 | 0.0007 | 0.0004 | 13.494 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1446 | 0.9659 | 8.2872 | 0.0012 | 0 | 17.033 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 50 | 1 | 1 | theoretical horizon | 0.3527 | 1.6406 | 13.268 | 0.0002 | 0 | 26.228 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.6133 | 0.6133 | 3.6845 | 0.0105 | 0.0084 | 158.86 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.3528 | 0.634 | 3.7849 | 0.0024 | 0.0012 | 46.378 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4645 | 0.7512 | 6.3989 | 0.0078 | 0.0067 | 46.244 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 40 | 1 | 1 | theoretical horizon | 0.119 | 1.5802 | 5.171 | 0.0012 | 0 | 12.444 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 20 | 1 | 1 | theoretical horizon | 0.1282 | 2.3897 | 8.8684 | 0.001 | 0 | 9.7283 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 10 | 1 | 1 | theoretical horizon | 0.08 | 2.0395 | 33.786 | 0.0029 | 0 | 9.8619 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.4085 | 2.1733 | 8.7333 | 0.0068 | 0 | 42.065 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 30 | 1 | 1 | theoretical horizon | 0.422 | 2.4879 | 4.7044 | 0.0008 | 0 | 28.687 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2793 | 0.492 | 2.9465 | 0.0034 | 0.0024 | 39.121 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1725 | 0.3917 | 5.6608 | 0.01 | 0.0095 | 22.168 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.3177 | 0.4975 | 5.6634 | 0.0026 | 0.0022 | 31.671 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.1983 | 1.5408 | 20.271 | 0.0008 | 0 | 16.678 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2362 | 0.3821 | 3.6361 | 0.0004 | 0.0003 | 38.196 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2699 | 0.5162 | 3.6461 | 0.0021 | 0.0016 | 38.314 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2329 | 0.4873 | 3.7395 | 0.0036 | 0.0029 | 38.318 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5074 | 0.7169 | 3.4685 | 0.0066 | 0.0053 | 39.876 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2606 | 0.5789 | 3.7981 | 0.0038 | 0.0018 | 42.142 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 80 | 1 | 2 | micro half split | 0.5958 | 2.2433 | 5.9329 | 0.0045 | 0.0023 | 62.244 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 40 | 1 | 1 | micro half split | 1.0286 | 2.6508 | 4.3646 | 0.0034 | 0 | 97.953 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6389 | 1.2032 | 4.3261 | 0.0139 | 0.0112 | 84.325 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6645 | 1.0378 | 3.7395 | 0.0238 | 0.0192 | 84.445 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5745 | 0.9202 | 4.1811 | 0.0595 | 0.05 | 85.172 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 80 | 1 | 2 | macro half split | 0.2244 | 1.8094 | 5.0376 | 0.0172 | 0.0037 | 29.867 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 100 | 1 | 3 | micro half split | 0.6895 | 3.3365 | 5.342 | 0.0291 | 0.0166 | 50.663 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.4864 | 1.8986 | 7.375 | 0.0383 | 0.028 | 28.175 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3069 | 1.5999 | 4.0191 | 0.0369 | 0.0288 | 28.112 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8681 | 1.0517 | 2.7417 | 0.0209 | 0.0159 | 28.448 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6926 | 0.8226 | 2.3936 | 0.0182 | 0.0142 | 28.427 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3414 | 0.4459 | 1.1761 | 0.0039 | 0.0025 | 28.213 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2103 | 0.368 | 1.9897 | 0.0035 | 0.0025 | 28.485 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1661 | 0.3502 | 1.7522 | 0.0038 | 0.0023 | 28.64 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1167 | 2.8451 | 6.7642 | 0.019 | 0.0043 | 12.156 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 40 | 1 | 1 | macro half split | 0.1262 | 3.0067 | 6.6851 | 0.0033 | 0 | 11.871 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1508 | 3.6777 | 6.6409 | 0.0068 | 0.0018 | 12.028 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1581 | 3.7838 | 6.4717 | 0.0036 | 0.0058 | 11.913 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0906 | 2.1833 | 8.0115 | 0.0109 | 0.0083 | 11.848 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1577 | 4.4067 | 8.3394 | 0.0028 | 0.0009 | 13.504 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1782 | 4.8429 | 6.739 | 0.0275 | 0.002 | 14.108 |
