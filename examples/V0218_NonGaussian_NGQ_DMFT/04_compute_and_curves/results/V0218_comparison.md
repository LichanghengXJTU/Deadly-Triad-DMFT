# V0218 macro and micro comparison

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
| All conditions | 104 | 0.3917 (100) | 0.9329 (100) | 5.0275 (100) | 0.0082 (100) | 0.0045 (100) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.7306 (16) | 1.0232 (16) | 2.0381 (16) | 0.02855 (16) | 0.02495 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.41485 (20) | 1.3032 (20) | 3.9436 (20) | 0.01095 (20) | 0.00735 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.39775 (12) | 1.0152 (12) | 2.5728 (12) | 0.0019 (12) | 0 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.3051 (14) | 0.848 (14) | 6.0076 (14) | 0.0033 (14) | 0.0006 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.2904 (12) | 0.62465 (12) | 6.4654 (12) | 0.0034 (12) | 0.0019 (12) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.4672 (12) | 0.88355 (12) | 5.8529 (12) | 0.0055 (12) | 0.00275 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.34345 (14) | 1.1732 (14) | 3.1517 (14) | 0.01035 (14) | 0.0039 (14) |

## Paired measurements by condition

[Atlas](V0218_all_conditions_atlas.png) · [All observables and event times](V0218_grid_all_conditions_metrics.csv) · [Contrast panels](V0218_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2188 | 0.3117 | 7.4598 | 0.0081 | 0.0069 | 41.791 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2215 | 0.3131 | 12.615 | 0.0066 | 0.0052 | 41.922 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1752 | 0.269 | 4.1736 | 0.0061 | 0.0049 | 42.065 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1387 | 0.2127 | 72.192 | 0.0092 | 0.0082 | 40.291 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.468 | 0.5927 | 1.7541 | 0.0159 | 0.0071 | 75.252 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7976 | 1.0525 | 3.0635 | 0.0253 | 0.0191 | 75.969 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7128 | 0.999 | 1.5634 | 0.0221 | 0.0136 | 95.148 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9626 | 1.0474 | 1.8576 | 0.0236 | 0.0115 | 102.15 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5701 | 0.8555 | 1.9784 | 0.0534 | 0.0417 | 196.68 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.2519 | 1.769 | 1.6475 | 0.065 | 0.0549 | 197.12 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7018 | 1.0824 | 1.4794 | 0.1116 | 0.0961 | 195.58 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.0035 | 1.1866 | 1.5301 | 0.1549 | 0.1352 | 187.25 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9487 | 1.1697 | 2.0977 | 0.0318 | 0.0308 | 174.91 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7484 | 0.9971 | 3.1557 | 0.0558 | 0.0401 | 175.37 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.2312 | 2.2159 | 2.8087 | 0.1052 | 0.1086 | 174.55 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7852 | 1.2416 | 1.6067 | 0.0954 | 0.087 | 168.35 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3432 | 0.3632 | 6.5692 | 0.0058 | 0.0047 | 74.571 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4273 | 0.494 | 1.3258 | 0.021 | 0.0137 | 110.41 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.9381 | 2.2646 | 3.8869 | 0.018 | 0.012 | 186.6 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.8686 | 1.2649 | 2.6984 | 0.0422 | 0.0368 | 182.36 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3865 | 0.4209 | 21.481 | 0.0159 | 0.0152 | 71.596 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.5445 | 0.6119 | 3.228 | 0.0153 | 0.01 | 99.202 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 2.0964 | 2.486 | 2.7926 | 0.0393 | 0.0307 | 188.28 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.4208 | 2.2079 | 8.2963 | 0.0237 | 0.0183 | 178.04 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1952 | 0.2965 | 10.26 | 0.0066 | 0.004 | 31.038 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.706 | 0.9577 | 1.8995 | 0.036 | 0.0307 | 76.153 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.9229 | 1.1881 | 3.7691 | 0.0785 | 0.07 | 202.93 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.8725 | 1.6662 | 2.3998 | 0.0365 | 0.0311 | 170.97 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2888 | 0.7877 | 5.2414 | 0.0001 | 0 | 30.557 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1603 | 0.8749 | 2.1938 | 0 | 0 | 27.615 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.4366 | 6.9465 | 6.4424 | 0.0004 | 0 | 19.541 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2758 | 4.2704 | 3.3656 | 0.0006 | 0 | 19.773 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.4024 | 1.4478 | 5.1346 | 0 | 0 | 45.175 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.1717 | 1.3415 | 4.0004 | 0 | 0 | 30.059 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.1981 | 4.0162 | 6.5656 | 0.0002 | 0 | 22.171 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.1821 | 3.7701 | 6.5935 | 0.0002 | 0 | 22.093 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3996 | 0.5725 | 3.1088 | 0.0146 | 0.0081 | 77.457 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5581 | 0.7227 | 2.47 | 0.0746 | 0.0607 | 76.738 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4747 | 0.7224 | 2.6757 | 0.0328 | 0.0187 | 95.637 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5709 | 0.7744 | 1.5777 | 0.098 | 0.0791 | 103.33 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.44 | 2.4627 | 3.2411 | 0.0018 | 0 | 27.268 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3172 | 1.7101 | 2.9316 | 0.0009 | 0 | 27.905 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.5508 | 2.8301 | 3.4696 | 0.002 | 0 | 34.481 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0848 | 0.464 | 0.851 | 0.0076 | 0 | 31.915 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1947 | 1.0708 | 2.0519 | 0.0001 | 0 | 27.454 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1766 | 0.9597 | 2.2743 | 0.0003 | 0 | 27.507 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3959 | 2.1015 | 2.7471 | 0.0002 | 0 | 33.798 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2779 | 1.497 | 2.2534 | 0.0001 | 0 | 32.128 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2668 | 0.3689 | 9.1467 | 0.0053 | 0.0043 | 32.133 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1867 | 0.2894 | 8.1008 | 0.003 | 0.0017 | 31.656 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1953 | 0.2963 | 8.7941 | 0.0148 | 0.012 | 31.202 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 60 | 1 | 2 | macro half split | 0.3319 | 0.9039 | 5.3985 | 0.0024 | 0.0007 | 30.997 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 50 | 1 | 2 | micro half split | 0.3752 | 1.0195 | 5.9629 | 0.0109 | 0.0005 | 31.058 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 30 | 1 | 1 | macro half split | 0.4518 | 1.2269 | 5.1901 | 0.0012 | 0 | 30.859 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3061 | 0.8323 | 5.5384 | 0 | 0 | 30.773 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3041 | 0.8283 | 6.1877 | 0.0002 | 0 | 30.68 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.5468 | 1.5657 | 4.9588 | 0.0085 | 0.0146 | 50.403 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.6046 | 1.7117 | 6.0522 | 0.0063 | 0.0049 | 43.444 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 55 | 1 | 2 | theoretical horizon | 0.3914 | 1.1137 | 5.5442 | 0.0046 | 0.002 | 35.711 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.3038 | 0.8637 | 5.4045 | 0.0003 | 0.0001 | 29.195 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.2154 | 0.6114 | 6.094 | 0.0036 | 0 | 20.944 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 50 | 1 | 1 | theoretical horizon | 0.2088 | 0.5918 | 6.2566 | 0.0016 | 0 | 15.854 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.3217 | 0.3217 | 8.8974 | 0.015 | 0.012 | 82.429 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 500 | 3 | 11 | micro half split | 0.3428 | 0.4106 | 25.282 | 0.0105 | 0.011 | 62.363 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 960 | 4 | 20 | micro half split | 0.2994 | 0.4169 | 22.768 | 0.0163 | 0.017 | 41.706 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 40 | 1 | 1 | theoretical horizon | 0.2814 | 0.8939 | 6.1174 | 0.0003 | 0 | 26.321 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 20 | 1 | 1 | theoretical horizon | 0.2492 | 1.1004 | 6.7319 | 0.0011 | 0 | 19.409 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 10 | 1 | 1 | theoretical horizon | 0.1455 | 0.8867 | 5.9452 | 0.0007 | 0 | 14.643 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.5333 | 0.9361 | 6.2487 | 0.0012 | 0 | 50.401 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 30 | 1 | 1 | theoretical horizon | 0.6628 | 1.2092 | 5.7265 | 0.0001 | 0 | 46.019 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1982 | 0.262 | 6.6821 | 0.0056 | 0.0038 | 43.399 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2213 | 0.3141 | 6.0871 | 0.0094 | 0.009 | 41.255 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2145 | 0.3008 | 6.7604 | 0.0111 | 0.0109 | 39.29 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.3864 | 0.8324 | 5.0962 | 0 | 0 | 37.863 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1996 | 0.2735 | 8.0611 | 0.0005 | 0.0003 | 41.597 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2314 | 0.3321 | 7.4862 | 0.0025 | 0.0015 | 41.547 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2061 | 0.3002 | 8.2087 | 0.0065 | 0.0051 | 41.482 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 130 | 1 | 3 | micro half split | 0.4488 | 0.8934 | 5.3599 | 0.0036 | 0.0024 | 41.541 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 50 | 1 | 2 | micro half split | 0.392 | 0.7801 | 5.6589 | 0.0239 | 0.0008 | 42.305 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 60 | 1 | 2 | micro half split | 0.4407 | 0.8737 | 5.9224 | 0.002 | 0.0007 | 44.014 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 40 | 1 | 1 | micro half split | 0.5364 | 1.0637 | 5.7835 | 0.0025 | 0 | 48.071 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5466 | 0.936 | 2.0248 | 0.0045 | 0.0031 | 76.823 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7133 | 0.979 | 1.7466 | 0.0201 | 0.017 | 76.884 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8211 | 0.9578 | 2.7259 | 0.0185 | 0.0148 | 76.297 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4856 | 0.5678 | 9.1451 | 0.0749 | 0.0371 | 76.409 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8197 | 0.9028 | 9.4228 | 0.2435 | 0.2067 | 107.71 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5649 | 1.7694 | 21.613 | 0.0436 | 0.0318 | 42.121 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3803 | 1.5501 | 10.086 | 0.0422 | 0.0332 | 41.269 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9057 | 1.0081 | 6.5924 | 0.0209 | 0.0159 | 42.334 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7195 | 0.7996 | 4.3266 | 0.01 | 0.0073 | 42.014 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3546 | 0.4001 | 2.4685 | 0.0073 | 0.006 | 41.758 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2031 | 0.2448 | 2.256 | 0.0083 | 0.0064 | 41.961 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1192 | 0.1509 | 8.5609 | 0.0059 | 0.0038 | 42.171 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.5678 | 2.6696 | 2.8873 | 0.0107 | 0.0004 | 32.171 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.4136 | 1.8976 | 2.214 | 0.0039 | 0.0002 | 33.208 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.2912 | 1.3382 | 3.416 | 0.0097 | 0.0001 | 33.099 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1714 | 0.7879 | 2.0174 | 0.0165 | 0.0007 | 32.882 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.2032 | 0.9298 | 2.2644 | 0.0057 | 0.0006 | 32.928 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.3323 | 3.4134 | 3.7066 | 0.037 | 0.0026 | 28.257 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.3065 | 3.0562 | 2.8156 | 0.019 | 0.004 | 29.109 |
