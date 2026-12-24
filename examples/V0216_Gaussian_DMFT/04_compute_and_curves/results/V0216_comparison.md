# V0216 macro and micro comparison

Gaussian DMFT integrates observables over the predicted field law. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2.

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
| All conditions | 104 | 0.38535 (102) | 0.5389 (102) | 3.6742 (102) | 0.0646 (102) | 0.044 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.6394 (16) | 0.91145 (16) | 2.1511 (16) | 0.11235 (16) | 0.0817 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.6867 (20) | 0.91645 (20) | 3.4247 (20) | 0.1155 (20) | 0.08005 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.44685 (12) | 0.75665 (12) | 2.0151 (12) | 0.44235 (12) | 0.2985 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.1719 (14) | 0.27625 (14) | 5.9291 (14) | 0.0301 (14) | 0.0209 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.18595 (14) | 0.29805 (14) | 5.4531 (14) | 0.0419 (14) | 0.02835 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.28725 (12) | 0.4042 (12) | 5.5147 (12) | 0.058 (12) | 0.03515 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.5402 (14) | 0.7815 (14) | 2.2346 (14) | 0.1819 (14) | 0.13805 (14) |

## Paired measurements by condition

[Atlas](V0216_all_conditions_atlas.png) · [All observables and event times](V0216_grid_all_conditions_metrics.csv) · [Contrast panels](V0216_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1844 | 0.2603 | 6.3684 | 0.0553 | 0.0394 | 43.818 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.189 | 0.2785 | 6.1883 | 0.0555 | 0.0399 | 43.852 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1512 | 0.2303 | 3.4381 | 0.0207 | 0.0174 | 43.966 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1239 | 0.1907 | 2.4799 | 0.0321 | 0.0191 | 42.285 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.367 | 0.518 | 1.8354 | 0.1594 | 0.1264 | 75.449 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6715 | 0.9181 | 3.0137 | 0.1299 | 0.0944 | 76.205 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6272 | 0.9175 | 1.9355 | 0.6324 | 0.463 | 95.343 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6563 | 0.7598 | 2.0168 | 1.1186 | 0.8272 | 102.29 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6516 | 0.8754 | 1.6545 | 0.2747 | 0.1768 | 196.48 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.0657 | 1.7457 | 1.9048 | 0.1481 | 0.1024 | 196.5 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6636 | 1.0454 | 1.8483 | 0.4109 | 0.3216 | 195.22 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9444 | 1.2043 | 2.8029 | 1.3871 | 1.0183 | 186.31 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5977 | 0.9054 | 2.2854 | 0.0433 | 0.0242 | 174.2 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7698 | 1.0463 | 1.5299 | 0.0948 | 0.069 | 174.79 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.2606 | 2.0635 | 3.2329 | 0.0565 | 0.0409 | 174.33 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.555 | 1.0259 | 1.6991 | 0.0317 | 0.0218 | 168.01 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2905 | 0.3081 | 5.5342 | 0.0532 | 0.0423 | 77.905 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.5016 | 0.5734 | 1.7125 | 0.0511 | 0.0382 | 113.97 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.5893 | 0.8638 | 4.2046 | 0.0627 | 0.0513 | 186.9 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.0094 | 1.481 | 2.939 | 0.012 | 0.0106 | 181.87 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3004 | 0.3289 | 4.9 | 0.0282 | 0.0216 | 74.556 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4722 | 0.5434 | 2.2027 | 0.1893 | 0.1478 | 102.09 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.9961 | 2.4891 | 2.7105 | 0.1053 | 0.0732 | 188.98 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.7104 | 2.464 | 2.1125 | 0.0208 | 0.0187 | 178.38 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1704 | 0.2747 | 6.276 | 0.0183 | 0.0116 | 32.629 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7008 | 0.9662 | 2.1465 | 0.4192 | 0.3047 | 76.276 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6726 | 0.8667 | 2.1696 | 0.0947 | 0.0666 | 200.87 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.8932 | 1.6241 | 1.7781 | 0.1257 | 0.0869 | 169.37 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1581 | 0.2575 | 5.087 | 0.2043 | 0.1314 | 32.658 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3906 | 0.5344 | 2.1059 | 0.1786 | 0.1039 | 77.458 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.1582 | 2.3638 | 3.9104 | 0.1972 | 0.1314 | 202.52 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.9986 | 1.7693 | 1.4938 | 0.022 | 0.0123 | 170.01 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.4593 | 0.6781 | 60.607 | 2.9176 | 1.6864 | 52.607 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 4.3788 | 4.7528 | 24.605 | 8.5287 | 8.1538 | 79.422 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 12.555 | 13.399 | 22.635 | 6.8571 | 6.7299 | 193.11 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 6.6447 | 7.4891 | 9.0842 | 4.232 | 3.9609 | 178.98 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3973 | 0.5559 | 1.8585 | 0.2888 | 0.1944 | 76.192 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3834 | 0.5274 | 2.001 | 0.0201 | 0.0107 | 76.746 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5719 | 0.8168 | 1.8233 | 0.6399 | 0.4556 | 95.661 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3961 | 0.6145 | 1.6899 | 3.0612 | 2.2204 | 103.07 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4175 | 0.883 | 2.07 | 0.0723 | 0.0478 | 76.716 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4746 | 0.7544 | 2.3652 | 0.445 | 0.3068 | 76.476 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6341 | 1.0073 | 2.0789 | 0.2138 | 0.1083 | 95.909 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6457 | 0.7589 | 2.4346 | 1.7424 | 1.3545 | 104.02 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4191 | 0.5927 | 2.0291 | 0.395 | 0.2603 | 77.227 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6377 | 0.7915 | 1.7447 | 0.4397 | 0.2902 | 76.704 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.9244 | 1.2496 | 2.6874 | 0.617 | 0.4272 | 98.321 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3531 | 0.5446 | 1.9818 | 1.6801 | 1.1127 | 106.15 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2276 | 0.3348 | 7.6027 | 0.0269 | 0.0175 | 32.85 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1626 | 0.2626 | 6.8523 | 0.0086 | 0.0057 | 32.888 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1509 | 0.2338 | 6.2457 | 0.0312 | 0.0218 | 32.754 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1607 | 0.265 | 5.9618 | 0.0332 | 0.0222 | 32.67 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1693 | 0.2771 | 5.8963 | 0.033 | 0.0211 | 32.853 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2184 | 0.4127 | 5.7341 | 0.0152 | 0.0094 | 32.809 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1694 | 0.2724 | 5.1064 | 0.029 | 0.0207 | 32.802 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1744 | 0.2853 | 5.1697 | 0.0233 | 0.0145 | 32.794 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.2276 | 0.4403 | 10.915 | 0.3467 | 0.2555 | 56.782 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.2255 | 0.4571 | 9.4507 | 0.0362 | 0.0247 | 47.583 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1805 | 0.3126 | 6.6208 | 0.0366 | 0.0266 | 38.133 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1749 | 0.2754 | 5.3356 | 0.0665 | 0.0473 | 30.83 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1558 | 0.2197 | 4.4724 | 0.0034 | 0.0015 | 21.693 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.132 | 0.1881 | 4.4309 | 0.0037 | 0.0015 | 19.259 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.3043 | 0.3043 | 5.4544 | 0.0278 | 0.0171 | 87.036 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.2812 | 0.3281 | 5.3965 | 0.0263 | 0.018 | 65.932 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.243 | 0.3361 | 5.464 | 0.0246 | 0.0165 | 44.051 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1508 | 0.2612 | 5.4519 | 0.078 | 0.0555 | 27.808 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1879 | 0.3512 | 5.8524 | 0.0407 | 0.0263 | 20.475 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1352 | 0.2731 | 5.467 | 0.0431 | 0.0304 | 20.274 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1269 | 0.3176 | 5.6183 | 0.0146 | 0.0108 | 20.436 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2322 | 0.307 | 5.2766 | 0.074 | 0.04 | 55.475 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2281 | 0.3214 | 5.2878 | 0.0735 | 0.0457 | 49.267 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1674 | 0.2263 | 5.3474 | 0.05 | 0.0364 | 45.583 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1814 | 0.2615 | 5.2211 | 0.0431 | 0.0366 | 42.737 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.184 | 0.2616 | 5.3852 | 0.0176 | 0.0161 | 40.379 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1728 | 0.2548 | 6.1202 | 0.0061 | 0.0063 | 38.611 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2007 | 0.2918 | 15.887 | 0.0543 | 0.0462 | 36.982 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1683 | 0.2312 | 6.8496 | 0.0006 | 0.0005 | 41.601 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.219 | 0.3181 | 6.3458 | 0.005 | 0.0038 | 41.632 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2004 | 0.3011 | 5.5797 | 0.0271 | 0.0196 | 42.234 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1833 | 0.2574 | 5.4497 | 0.0167 | 0.0124 | 43.874 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1952 | 0.2765 | 5.8719 | 0.0484 | 0.0328 | 49.938 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2574 | 0.3728 | 7.4579 | 0.0676 | 0.0375 | 67.064 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3171 | 0.4356 | 8.4579 | 0.1999 | 0.07 | 94.755 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4628 | 0.857 | 1.7475 | 0.0185 | 0.0147 | 76.901 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3873 | 0.6054 | 1.7234 | 0.0947 | 0.0705 | 76.725 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5153 | 0.6628 | 1.7837 | 0.4504 | 0.3042 | 76.349 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5133 | 0.6026 | 2.0919 | 1.132 | 0.7504 | 78.847 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8572 | 0.9416 | 2.5323 | 2.5663 | 1.9574 | 111.14 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5558 | 1.7579 | 22.229 | 0.0326 | 0.0227 | 44.059 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3874 | 1.5593 | 10.393 | 0.0232 | 0.0181 | 43.226 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9171 | 1.0266 | 6.7351 | 0.0037 | 0.0024 | 44.19 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7184 | 0.7996 | 4.6344 | 0.0053 | 0.0023 | 43.974 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3642 | 0.4188 | 2.2262 | 0.0293 | 0.0216 | 43.714 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2051 | 0.2496 | 1.5219 | 0.0236 | 0.0175 | 43.929 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1268 | 0.1725 | 2.2592 | 0.0692 | 0.0488 | 44.091 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.5936 | 0.9909 | 2.243 | 4.5167 | 3.3234 | 74.79 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4329 | 0.7634 | 2.4305 | 3.8239 | 2.8397 | 76.443 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.3195 | 0.5199 | 1.8424 | 0.2946 | 0.2273 | 75.844 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.5091 | 0.6385 | 1.5282 | 2.6821 | 1.9036 | 77.079 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2326 | 0.3825 | 1.5803 | 0.6633 | 0.4793 | 76.722 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.9706 | 1.4892 | 2.0951 | 1.9174 | 1.3713 | 195.99 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.5713 | 1.1921 | 1.2452 | 3.3713 | 2.435 | 199.54 |
