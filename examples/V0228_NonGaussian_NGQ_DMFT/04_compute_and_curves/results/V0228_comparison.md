# V0228 macro and micro comparison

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
| All conditions | 104 | 0.4419 (100) | 0.933 (100) | 4.9934 (100) | 0.0082 (100) | 0.0045 (100) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.7345 (16) | 1.0496 (16) | 2.3728 (16) | 0.03195 (16) | 0.029 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.4737 (20) | 1.3857 (20) | 4.8773 (20) | 0.0107 (20) | 0.00635 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.4663 (12) | 1.3693 (12) | 2.5872 (12) | 0.0019 (12) | 0 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.3081 (14) | 0.85265 (14) | 5.9505 (14) | 0.0034 (14) | 0.0006 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.292 (12) | 0.6872 (12) | 6.4173 (12) | 0.0034 (12) | 0.0019 (12) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.4659 (12) | 0.7884 (12) | 5.7121 (12) | 0.00555 (12) | 0.00275 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.5135 (14) | 1.399 (14) | 3.4332 (14) | 0.01045 (14) | 0.004 (14) |

## Paired measurements by condition

[Atlas](V0228_all_conditions_atlas.png) · [All observables and event times](V0228_grid_all_conditions_metrics.csv) · [Contrast panels](V0228_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2187 | 0.3116 | 7.4685 | 0.0081 | 0.0069 | 41.992 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2214 | 0.3131 | 11.923 | 0.0066 | 0.0053 | 42.151 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1762 | 0.2711 | 4.2004 | 0.0061 | 0.0049 | 42.268 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1393 | 0.2142 | 72.031 | 0.0091 | 0.0081 | 40.546 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4299 | 0.5583 | 1.6785 | 0.0145 | 0.0056 | 70.475 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9325 | 1.118 | 2.9411 | 0.0318 | 0.0246 | 70.952 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7226 | 1.0242 | 1.7143 | 0.0165 | 0.0087 | 92.051 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.0007 | 1.0751 | 1.631 | 0.0305 | 0.0267 | 97.852 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5936 | 0.8217 | 1.7498 | 0.0554 | 0.0445 | 196.16 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3871 | 1.7611 | 1.4716 | 0.0614 | 0.0515 | 196.8 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7691 | 1.1577 | 1.4853 | 0.0905 | 0.0749 | 194.4 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.0635 | 1.2827 | 1.4007 | 0.1647 | 0.1414 | 187.1 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9374 | 1.1438 | 1.9808 | 0.0321 | 0.0313 | 175.38 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7464 | 0.9812 | 2.8275 | 0.0496 | 0.0356 | 175.58 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.2863 | 2.3769 | 2.8994 | 0.0964 | 0.1001 | 174.18 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6414 | 1.0861 | 2.7649 | 0.1068 | 0.0986 | 169.39 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3429 | 0.3629 | 6.5228 | 0.0057 | 0.0047 | 74.587 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3905 | 0.4582 | 1.3451 | 0.0276 | 0.0193 | 80.726 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.841 | 2.1195 | 3.6837 | 0.0235 | 0.0177 | 186.68 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.9142 | 1.2928 | 2.7397 | 0.0391 | 0.034 | 182.73 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3862 | 0.4206 | 19.942 | 0.015 | 0.0146 | 71.615 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4991 | 0.5633 | 3.5253 | 0.0148 | 0.008 | 89.717 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 2.1116 | 2.4674 | 2.7286 | 0.0416 | 0.0323 | 187.88 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.4118 | 2.1728 | 7.6113 | 0.0239 | 0.0189 | 178.09 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1951 | 0.2958 | 10.115 | 0.0066 | 0.004 | 31.346 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6949 | 0.9316 | 2.1237 | 0.0308 | 0.0271 | 73.164 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.722 | 0.9522 | 2.6926 | 0.0607 | 0.0552 | 201.34 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.843 | 1.4897 | 2.0039 | 0.0389 | 0.0342 | 171.04 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2843 | 0.7741 | 5.21 | 0.0001 | 0 | 30.902 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2597 | 0.9735 | 2.3391 | 0 | 0 | 45.156 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.9158 | 7.2924 | 7.8508 | 0.0004 | 0 | 39.26 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.4232 | 5.158 | 4.7693 | 0.0006 | 0 | 25.539 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.4175 | 1.4785 | 5.0906 | 0 | 0 | 47.126 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.4483 | 1.7754 | 4.9852 | 0 | 0 | 68.163 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.524 | 3.5099 | 6.4593 | 0.0002 | 0 | 68.956 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.2988 | 3.9121 | 16.558 | 0.0002 | 0 | 37 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3797 | 0.5298 | 5.2732 | 0.0105 | 0.0101 | 75.659 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5453 | 0.6923 | 2.0898 | 0.0765 | 0.0623 | 73.563 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5392 | 0.9981 | 3.987 | 0.0327 | 0.0204 | 93.87 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5467 | 0.6674 | 1.7357 | 0.0623 | 0.0506 | 101 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.4853 | 2.4596 | 3.8823 | 0.0018 | 0 | 30.14 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3817 | 1.8621 | 2.5502 | 0.0009 | 0 | 30.936 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.609 | 2.828 | 2.6242 | 0.002 | 0 | 38.152 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1065 | 0.5192 | 1.4384 | 0.0076 | 0 | 36.052 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.427 | 1.6289 | 2.1806 | 0.0001 | 0 | 44.67 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.296 | 1.1097 | 2.7113 | 0.0003 | 0 | 45.013 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.4567 | 1.6499 | 1.9306 | 0.0002 | 0 | 54.397 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.4759 | 1.7483 | 2.8895 | 0.0001 | 0 | 52.317 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2677 | 0.371 | 9.1715 | 0.0052 | 0.0042 | 32.458 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1889 | 0.2939 | 8.1498 | 0.0032 | 0.0019 | 32.004 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1949 | 0.2966 | 8.1784 | 0.0136 | 0.0109 | 31.544 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 60 | 1 | 2 | macro half split | 0.3175 | 0.8629 | 5.2995 | 0.0025 | 0.0007 | 31.338 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 50 | 1 | 2 | micro half split | 0.3626 | 0.9845 | 5.8475 | 0.0108 | 0.0005 | 31.384 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 30 | 1 | 1 | macro half split | 0.4418 | 1.2 | 5.0603 | 0.0012 | 0 | 31.154 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3105 | 0.8424 | 5.4 | 0 | 0 | 31.108 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3057 | 0.8305 | 6.273 | 0.0002 | 0 | 31.033 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.5661 | 1.6148 | 4.874 | 0.0094 | 0.0154 | 51.065 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.6115 | 1.7282 | 6.2087 | 0.0066 | 0.0049 | 43.84 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 55 | 1 | 2 | theoretical horizon | 0.398 | 1.1297 | 5.598 | 0.0044 | 0.002 | 36.052 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.3041 | 0.8634 | 5.3699 | 0.0003 | 0.0001 | 29.417 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.2151 | 0.6104 | 6.0536 | 0.0036 | 0 | 21.076 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 50 | 1 | 1 | theoretical horizon | 0.2152 | 0.6103 | 6.1191 | 0.0016 | 0 | 15.946 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.3217 | 0.3217 | 8.8224 | 0.0155 | 0.0123 | 82.429 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 380 | 2 | 8 | micro half split | 0.442 | 0.5443 | 7.7902 | 0.0084 | 0.0058 | 62.431 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 960 | 4 | 20 | micro half split | 0.2981 | 0.4125 | 22.351 | 0.0141 | 0.015 | 41.902 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 40 | 1 | 1 | theoretical horizon | 0.2859 | 0.9059 | 5.9084 | 0.0003 | 0 | 26.757 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 20 | 1 | 1 | theoretical horizon | 0.2543 | 1.115 | 6.9308 | 0.0011 | 0 | 20.1 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 10 | 1 | 1 | theoretical horizon | 0.1492 | 0.9009 | 5.2576 | 0.0007 | 0 | 15.546 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.5325 | 0.9344 | 6.21 | 0.0012 | 0 | 50.5 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 30 | 1 | 1 | theoretical horizon | 0.6698 | 1.2213 | 5.7544 | 0.0001 | 0 | 46.151 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1985 | 0.2625 | 6.6245 | 0.0056 | 0.0038 | 43.51 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2221 | 0.3155 | 6.0581 | 0.0094 | 0.009 | 41.392 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2143 | 0.3003 | 6.749 | 0.0111 | 0.0109 | 39.42 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.3855 | 0.8301 | 5.0016 | 0 | 0 | 38 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1999 | 0.2741 | 8.0394 | 0.0004 | 0.0002 | 41.803 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2356 | 0.3394 | 7.4559 | 0.0025 | 0.0016 | 41.776 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2068 | 0.3014 | 8.3448 | 0.0065 | 0.005 | 41.69 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 130 | 1 | 3 | micro half split | 0.455 | 0.9056 | 5.4334 | 0.0033 | 0.0024 | 41.713 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 50 | 1 | 2 | micro half split | 0.3968 | 0.7891 | 5.6898 | 0.0239 | 0.0008 | 42.524 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 60 | 1 | 2 | micro half split | 0.4424 | 0.8764 | 5.9279 | 0.002 | 0.0007 | 44.203 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 40 | 1 | 1 | micro half split | 0.5343 | 1.0592 | 5.7345 | 0.0025 | 0 | 48.229 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5367 | 0.7445 | 1.7281 | 0.0046 | 0.0031 | 69.652 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6048 | 0.7877 | 2.1635 | 0.0185 | 0.0157 | 70.458 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7633 | 0.8663 | 2.8845 | 0.0172 | 0.0102 | 70.632 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4768 | 0.5796 | 2.8017 | 0.0522 | 0.0268 | 72.138 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 650 | 3 | 14 | micro half split | 1.1245 | 1.316 | 6.5462 | 0.1473 | 0.1121 | 98.626 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5645 | 1.7677 | 21.465 | 0.0436 | 0.0318 | 42.279 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3805 | 1.5505 | 10.016 | 0.0423 | 0.0333 | 41.455 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9065 | 1.0098 | 6.5756 | 0.021 | 0.016 | 42.564 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7193 | 0.7993 | 4.3203 | 0.0099 | 0.0073 | 42.243 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3539 | 0.3988 | 2.4857 | 0.0072 | 0.0059 | 41.963 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2043 | 0.2469 | 2.2744 | 0.0083 | 0.0064 | 42.184 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1199 | 0.1525 | 8.2223 | 0.0058 | 0.0037 | 42.393 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.5028 | 2.2562 | 1.952 | 0.011 | 0.0005 | 33.396 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.5242 | 2.2742 | 3.9506 | 0.0029 | 0.0001 | 35.031 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.3743 | 1.6605 | 2.6425 | 0.0096 | 0.0002 | 34.206 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1951 | 0.8554 | 1.6219 | 0.0164 | 0.0007 | 34.28 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.2825 | 1.2475 | 2.8166 | 0.0053 | 0.0006 | 33.907 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.6679 | 3.7634 | 4.8204 | 0.0376 | 0.0027 | 51.206 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.5739 | 3.1449 | 2.9158 | 0.016 | 0.0043 | 53.138 |
