# V0234 macro and micro comparison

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
| All conditions | 104 | 0.1535 (100) | 1.7103 (100) | 4.4247 (100) | 0.00635 (100) | 0.00305 (100) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.40455 (16) | 1.1594 (16) | 2.6568 (16) | 0.03895 (16) | 0.028 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.21075 (20) | 4.3812 (20) | 4.505 (20) | 0.01095 (20) | 0.0049 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.04585 (12) | 3.5694 (12) | 4.5934 (12) | 0.00565 (12) | 0 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.0803 (14) | 1.7559 (14) | 4.9466 (14) | 0.004 (14) | 0.00025 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.1011 (12) | 1.2694 (12) | 5.7469 (12) | 0.00315 (12) | 0.0009 (12) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.2183 (12) | 1.0974 (12) | 3.9303 (12) | 0.00635 (12) | 0.0036 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.07345 (14) | 2.1504 (14) | 5.6763 (14) | 0.0062 (14) | 0.0042 (14) |

## Paired measurements by condition

[Atlas](V0234_all_conditions_atlas.png) · [All observables and event times](V0234_grid_all_conditions_metrics.csv) · [Contrast panels](V0234_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1408 | 0.3908 | 5.8235 | 0.0031 | 0.0024 | 24.048 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1571 | 0.3984 | 5.3561 | 0.0059 | 0.0044 | 24.153 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1185 | 0.3991 | 4.3642 | 0.0025 | 0.0012 | 23.454 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0856 | 0.2177 | 6.3014 | 0.0089 | 0.0077 | 21.75 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.29 | 0.7696 | 2.343 | 0.0249 | 0.0196 | 51.243 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6577 | 1.0931 | 3.0999 | 0.0404 | 0.0304 | 51.472 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6147 | 1.2916 | 2.631 | 0.0375 | 0.0256 | 66.359 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.724 | 1.263 | 2.6615 | 0.0445 | 0.0374 | 68.957 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.219 | 0.8532 | 2.1036 | 0.0508 | 0.0384 | 85.612 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9516 | 2.409 | 3.0026 | 0.032 | 0.0254 | 85.956 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4738 | 1.1301 | 1.4931 | 0.0643 | 0.0497 | 91.742 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5786 | 1.4824 | 1.7018 | 0.0513 | 0.0431 | 83.992 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5738 | 1.5737 | 2.6521 | 0.0316 | 0.0251 | 82.848 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3353 | 1.2242 | 1.6301 | 0.0546 | 0.0391 | 82.979 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.744 | 2.5466 | 3.2091 | 0.0958 | 0.0949 | 88.097 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3178 | 1.1886 | 1.6498 | 0.0521 | 0.0431 | 82.117 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1485 | 0.4537 | 4.1991 | 0.0064 | 0.0054 | 23.446 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3466 | 0.9469 | 2.0419 | 0.0175 | 0.0131 | 50.177 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.9777 | 2.6568 | 4.1055 | 0.016 | 0.0094 | 94.918 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3907 | 1.6071 | 3.4498 | 0.0616 | 0.0531 | 94.904 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 500 | 3 | 11 | micro half split | 0.6937 | 2.6829 | 13.95 | 0.0023 | 0.0008 | 68.777 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 610 | 3 | 13 | micro half split | 0.6041 | 5.6582 | 5.914 | 0.0122 | 0.005 | 82.817 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 400 | 2 | 9 | macro half split | 0.265 | 9.9782 | 4.812 | 0.0173 | 0.0156 | 36.654 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.5 | 6.2057 | 11.601 | 0.0567 | 0.0529 | 107.08 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1565 | 0.3959 | 5.1038 | 0.0061 | 0.0048 | 28.58 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5009 | 1.1131 | 3.0615 | 0.0318 | 0.0237 | 55.973 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6398 | 1.6332 | 2.8746 | 0.048 | 0.0312 | 87.227 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5794 | 1.8361 | 3.3027 | 0.0893 | 0.0745 | 83.968 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0333 | 3.1043 | 3.9595 | 0.0018 | 0 | 3.5121 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 30 | 1 | 1 | micro half split | 0.0221 | 14.899 | 4.0197 | 0.0033 | 0 | 2.5207 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 30 | 1 | 1 | micro half split | 0.0208 | 20.452 | 9.2185 | 0.0051 | 0 | 1.9907 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0192 | 24.636 | 4.811 | 0.005 | 0 | 1.9907 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 14 | 1 | 1 | micro half split | 0.1072 | 8.0825 | 4.1902 | 0.0031 | 0 | 13.576 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 13 | 1 | 1 | macro half split | 0.0936 | 71.333 | 5.4597 | 0.0108 | 0 | 10.596 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 15 | 1 | 1 | micro half split | 0.078 | 66.292 | 7.5695 | 0.0111 | 0 | 8.632 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 19 | 1 | 1 | macro half split | 0.0827 | 61.896 | 9.0652 | 0.0038 | 0 | 8.6842 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3494 | 0.8284 | 3.0162 | 0.0137 | 0.0074 | 60.782 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6033 | 1.1551 | 3.4298 | 0.0491 | 0.0346 | 60.106 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 70 | 1 | 2 | micro half split | 0.063 | 3.1831 | 7.0357 | 0.0155 | 0.0038 | 4.798 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 80 | 1 | 2 | macro half split | 0.0415 | 2.1404 | 5.0123 | 0.0125 | 0.0002 | 4.6642 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0545 | 3.8929 | 8.976 | 0.0048 | 0 | 3.5758 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0612 | 4.1106 | 7.3777 | 0.0004 | 0 | 3.6989 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0502 | 3.246 | 4.5532 | 0.0049 | 0 | 4.0733 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0251 | 1.6401 | 3.4493 | 0.0076 | 0 | 3.985 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0212 | 14.575 | 4.057 | 0.0012 | 0 | 2.546 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0205 | 13.776 | 6.9263 | 0.0029 | 0 | 2.5233 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 30 | 1 | 1 | micro half split | 0.0391 | 24.972 | 4.6336 | 0.0064 | 0 | 2.4975 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0077 | 4.844 | 3.1384 | 0.0022 | 0 | 2.4385 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2152 | 0.4146 | 9.5587 | 0.0049 | 0.0038 | 20.023 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1505 | 0.3818 | 7.618 | 0.0029 | 0.0019 | 23.099 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2495 | 0.5019 | 5.1539 | 0.0163 | 0.0127 | 28.532 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1621 | 0.48 | 5.0787 | 0.004 | 0.0026 | 33.092 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2139 | 0.568 | 4.047 | 0.0119 | 0.0094 | 38.219 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.081 | 3.0346 | 4.6762 | 0.005 | 0 | 4.4774 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0559 | 3.312 | 3.7912 | 0.0005 | 0 | 3.8315 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0376 | 3.4489 | 3.472 | 0.0029 | 0 | 3.5346 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 16 | 1 | 1 | micro half split | 0.068 | 8.3142 | 3.9166 | 0.004 | 0 | 7.2889 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 42 | 1 | 1 | micro half split | 0.1017 | 11.414 | 6.0497 | 0.0055 | 0 | 5.2837 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 55 | 1 | 2 | theoretical horizon | 0.0457 | 3.7137 | 4.3997 | 0.0076 | 0.0028 | 3.7466 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0332 | 1.8546 | 4.8145 | 0.0012 | 0.0005 | 3.1651 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0329 | 1.0004 | 8.195 | 0.001 | 0 | 3.833 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 50 | 1 | 1 | theoretical horizon | 0.0796 | 1.6572 | 13.241 | 0.0005 | 0 | 5.9059 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.2354 | 0.6833 | 3.9572 | 0.0089 | 0.007 | 40.611 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.253 | 0.6722 | 3.6169 | 0.003 | 0.0018 | 42.749 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4074 | 0.7755 | 6.0707 | 0.0083 | 0.0075 | 42.931 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 30 | 1 | 1 | macro half split | 0.0386 | 1.7633 | 5.5792 | 0.0002 | 0 | 3.9663 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 20 | 1 | 1 | theoretical horizon | 0.0571 | 2.6839 | 9.1445 | 0.0013 | 0 | 4.4041 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 10 | 1 | 1 | theoretical horizon | 0.0491 | 2.4471 | 30.093 | 0.0029 | 0 | 5.7894 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.0602 | 2.4243 | 8.9213 | 0.0068 | 0 | 6.0791 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 30 | 1 | 1 | theoretical horizon | 0.0622 | 2.7535 | 5.3567 | 0.0016 | 0 | 4.1335 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2485 | 0.5445 | 3.013 | 0.0033 | 0.0023 | 34.655 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.14 | 0.4225 | 5.8762 | 0.0113 | 0.0108 | 19.572 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2714 | 0.5118 | 5.6176 | 0.0049 | 0.0045 | 27.495 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.034 | 1.9758 | 36.341 | 0.0005 | 0 | 3.0475 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2089 | 0.4082 | 3.6373 | 0.0002 | 0.0001 | 34.809 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2277 | 0.524 | 3.602 | 0.0019 | 0.0014 | 35.124 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1925 | 0.5029 | 3.5751 | 0.0027 | 0.0022 | 35.481 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4562 | 0.744 | 18.236 | 0.0059 | 0.0046 | 37.735 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 210 | 1 | 5 | macro half split | 0.0608 | 1.9597 | 3.6696 | 0.003 | 0.0011 | 6.2058 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 70 | 1 | 2 | micro half split | 0.1243 | 2.833 | 6.0723 | 0.0068 | 0.0026 | 11.188 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 20 | 1 | 1 | macro half split | 0.1835 | 2.7765 | 4.0423 | 0.0048 | 0 | 18.431 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3275 | 1.1596 | 4.2311 | 0.0115 | 0.0096 | 31.756 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4685 | 1.0868 | 3.8183 | 0.0221 | 0.0173 | 48.472 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4898 | 1.0793 | 4.4497 | 0.0603 | 0.0508 | 65.601 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5864 | 1.108 | 3.1476 | 0.0438 | 0.0215 | 74.496 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 70 | 1 | 2 | macro half split | 0.1152 | 3.0033 | 5.45 | 0.0272 | 0.0136 | 9.8176 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3342 | 1.9164 | 7.259 | 0.0429 | 0.0315 | 23.675 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1781 | 1.5864 | 3.8839 | 0.0389 | 0.0306 | 23.69 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7858 | 1.0702 | 2.78 | 0.0208 | 0.0159 | 24.127 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6299 | 0.8185 | 2.4912 | 0.0155 | 0.0124 | 23.975 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3031 | 0.4519 | 1.2745 | 0.0061 | 0.005 | 23.945 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1645 | 0.377 | 1.7948 | 0.0045 | 0.0033 | 23.997 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1094 | 0.3359 | 1.7506 | 0.0057 | 0.0039 | 24.077 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0291 | 3.1086 | 6.6537 | 0.0155 | 0.0026 | 2.9422 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 40 | 1 | 1 | macro half split | 0.0291 | 3.0568 | 5.6614 | 0.0015 | 0 | 2.901 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0353 | 3.7946 | 7.0879 | 0.0017 | 0.0011 | 2.8969 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0329 | 3.4768 | 5.6912 | 0.0041 | 0.0045 | 2.9027 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0224 | 2.3844 | 6.634 | 0.0063 | 0.0071 | 2.8909 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0362 | 4.4932 | 8.3044 | 0.002 | 0.0008 | 3.1222 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0375 | 4.5383 | 6.386 | 0.024 | 0.001 | 3.231 |
