# V0263 macro and micro comparison

NGQ-DMFT uses Q = 25600 particles. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2. Each microscopic replica uses one rollout of B transitions per update (CUDA paths = 1, horizon = B). The R replicas evolve independently. Their average estimates the observables after the update. Each rollout starts from a fresh uniform state. Trace norm averages the within-rollout RMS of incoming traces. The terminal trace is recorded separately and enters the particle weights. Dynamic M2 uses the first action of the next batch. Crossing one describes a single multiplier. A product over dependent steps requires its joint law.

Of 104 conditions, 100 have a paired checkpoint and 4 have none. The count with exactly one checkpoint is 38. Numerical failures affected 0 conditions.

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
| All conditions | 104 | 0.1313 (100) | 0.7218 (100) | 4.4248 (100) | 0.0022 (100) | 0.00135 (100) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.17885 (16) | 0.64965 (16) | 2.5266 (16) | 0.00915 (16) | 0.0068 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.16165 (20) | 0.9464 (20) | 4.9242 (20) | 0.00085 (20) | 0.00075 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.09655 (12) | 1.3862 (12) | 2.5156 (12) | 0.00165 (12) | 0 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.10695 (14) | 0.74295 (14) | 6.0232 (14) | 0.0008 (14) | 0.00015 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.1104 (12) | 0.66895 (12) | 6.4295 (12) | 0.001 (12) | 0.00035 (12) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.1365 (12) | 0.3507 (12) | 6.1328 (12) | 0.00225 (12) | 0.0014 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.12395 (14) | 1.4748 (14) | 3.2957 (14) | 0.0041 (14) | 0.0028 (14) |

## Paired measurements by condition

[Atlas](V0263_all_conditions_atlas.png) · [All observables and event times](V0263_grid_all_conditions_metrics.csv) · [Contrast panels](V0263_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.134 | 0.3049 | 7.2417 | 0.005 | 0.0041 | 15.08 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1327 | 0.3351 | 7.3173 | 0.0018 | 0.001 | 15.134 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1098 | 0.2652 | 4.1213 | 0.0015 | 0.0008 | 14.336 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0837 | 0.3091 | 2.5886 | 0.0074 | 0.0055 | 11.349 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1803 | 0.6281 | 2.1187 | 0.0085 | 0.0061 | 21.948 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1913 | 0.5868 | 2.6656 | 0.0029 | 0.0018 | 22.029 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2077 | 0.4131 | 2.8187 | 0.006 | 0.0058 | 25.999 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1338 | 0.5207 | 3.1584 | 0.0087 | 0.0075 | 23.624 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.186 | 0.9033 | 2.4039 | 0.0263 | 0.025 | 26.395 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1645 | 0.6712 | 2.1825 | 0.0279 | 0.0263 | 26.302 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1774 | 0.6931 | 1.5144 | 0.02 | 0.0168 | 28.246 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3004 | 0.7518 | 2.1404 | 0.0384 | 0.0313 | 24.203 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2246 | 0.7289 | 1.9923 | 0.0188 | 0.0148 | 26.261 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1464 | 0.8131 | 2.4646 | 0.0314 | 0.0255 | 26.252 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2167 | 1.2286 | 1.925 | 0.0096 | 0.005 | 27.858 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1827 | 1.1192 | 2.8275 | 0.0411 | 0.0317 | 24.486 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1065 | 0.2591 | 7.4205 | 0.0035 | 0.003 | 14.646 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1841 | 0.4339 | 2.2409 | 0.0032 | 0.0025 | 22.379 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1852 | 0.7324 | 2.88 | 0.005 | 0.0045 | 26.856 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2539 | 0.7147 | 2.0962 | 0.0226 | 0.0206 | 26.77 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.105 | 0.3025 | 6.7673 | 0.0007 | 0.0006 | 14.287 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1672 | 0.4135 | 2.1811 | 0.0007 | 0.0006 | 20.92 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1773 | 0.9986 | 2.0908 | 0.0018 | 0.0014 | 24.765 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1521 | 0.5551 | 1.624 | 0.001 | 0.0009 | 25.142 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1195 | 0.282 | 7.017 | 0.0025 | 0.0017 | 15.459 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1911 | 0.6462 | 2.8557 | 0.019 | 0.0151 | 22.226 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2546 | 1.1325 | 2.6894 | 0.0523 | 0.0492 | 26.935 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3676 | 1.5002 | 2.5579 | 0.0461 | 0.0439 | 26.697 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0917 | 0.8942 | 6.0124 | 0 | 0 | 8.6658 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1561 | 3.2917 | 5.1199 | 0 | 0 | 7.33 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.197 | 12.367 | 12.754 | 0.0002 | 0 | 5.2074 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1084 | 6.6225 | 5.9401 | 0.0003 | 0 | 5.2594 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.1988 | 1.6779 | 4.7284 | 0 | 0 | 20.194 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.1439 | 2.678 | 5.7673 | 0.0001 | 0 | 14.197 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.0846 | 4.251 | 5.5799 | 0.0004 | 0 | 11.044 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.1475 | 7.2394 | 8.8306 | 0.0001 | 0 | 11.149 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1754 | 0.4891 | 2.9253 | 0.0022 | 0.0012 | 22.467 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1661 | 0.6008 | 2.7076 | 0.0057 | 0.0053 | 22.373 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2575 | 0.5891 | 2.5959 | 0.0085 | 0.0063 | 26.837 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1654 | 0.4824 | 1.4286 | 0.0175 | 0.0153 | 24.616 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0543 | 1.1165 | 3.2376 | 0.0017 | 0 | 7.5486 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0614 | 1.273 | 1.8164 | 0.0005 | 0 | 7.486 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0931 | 1.8485 | 4.0255 | 0.0016 | 0 | 9.134 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0748 | 1.4995 | 2.501 | 0.0024 | 0 | 8.8167 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0755 | 1.5636 | 2.506 | 0.0002 | 0 | 7.4265 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.114 | 2.3151 | 2.2165 | 0.0001 | 0 | 7.4663 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1 | 1.986 | 2.5253 | 0 | 0 | 9.1369 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0769 | 1.5869 | 1.9132 | 0.0001 | 0 | 8.5888 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1376 | 0.358 | 9.1886 | 0.0023 | 0.0014 | 15.439 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1224 | 0.3018 | 8.0115 | 0.0033 | 0.0024 | 15.487 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.13 | 0.381 | 7.05 | 0.0022 | 0.0015 | 15.488 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.119 | 0.2829 | 6.6534 | 0.0069 | 0.0052 | 15.462 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.114 | 0.285 | 6.0685 | 0.0048 | 0.0035 | 15.471 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0958 | 0.9325 | 5.3184 | 0.001 | 0 | 8.6934 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0908 | 0.8865 | 5.259 | 0.0003 | 0 | 8.6604 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0849 | 0.8262 | 5.978 | 0.0001 | 0 | 8.6521 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.1779 | 2.1456 | 5.7852 | 0.0003 | 0.0001 | 12.488 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.114 | 1.3928 | 6.3646 | 0.0006 | 0.0003 | 10.433 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 55 | 1 | 2 | theoretical horizon | 0.0999 | 1.2203 | 5.6798 | 0.0002 | 0.0001 | 8.4484 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0833 | 1.0101 | 5.9124 | 0.0003 | 0.0002 | 6.9467 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0544 | 0.6597 | 5.846 | 0.0004 | 0 | 4.9498 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 50 | 1 | 1 | theoretical horizon | 0.0455 | 0.552 | 8.645 | 0.0017 | 0 | 3.7844 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.1153 | 0.2743 | 6.1957 | 0.001 | 0.0008 | 15.088 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.1225 | 0.2818 | 6.4089 | 0.0033 | 0.0026 | 15.138 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1344 | 0.3181 | 6.2348 | 0.0027 | 0.0021 | 15.144 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 40 | 1 | 1 | theoretical horizon | 0.1011 | 1.0154 | 7.0342 | 0.0013 | 0 | 8.4568 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 20 | 1 | 1 | theoretical horizon | 0.1449 | 1.5253 | 5.8767 | 0.0005 | 0 | 8.2968 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 10 | 1 | 1 | theoretical horizon | 0.1238 | 1.405 | 7.9353 | 0.0004 | 0 | 8.2452 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.0905 | 0.984 | 6.4501 | 0.0001 | 0 | 8.4208 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 30 | 1 | 1 | theoretical horizon | 0.0764 | 0.8716 | 6.2012 | 0.001 | 0 | 7.5344 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1044 | 0.3023 | 6.2409 | 0.0025 | 0.0018 | 14.669 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1055 | 0.2679 | 7.2157 | 0.0016 | 0.0015 | 14.093 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1412 | 0.4663 | 7.1169 | 0.0007 | 0.0007 | 13.882 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.0687 | 0.9844 | 8.7609 | 0.0001 | 0 | 5.9494 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1174 | 0.3123 | 6.666 | 0.0001 | 0.0001 | 14.957 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1076 | 0.2693 | 6.807 | 0.0007 | 0.0006 | 15.016 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1527 | 0.3141 | 6.439 | 0.0009 | 0.0006 | 15.035 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1132 | 0.3037 | 6.5193 | 0.0019 | 0.0013 | 15.147 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1404 | 0.3528 | 5.9929 | 0.0026 | 0.0015 | 15.384 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1299 | 0.3486 | 6.2728 | 0.0041 | 0.0026 | 16.091 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1326 | 0.3195 | 6.6341 | 0.0133 | 0.0109 | 17.171 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0868 | 0.4259 | 2.4396 | 0.0004 | 0.0003 | 10.157 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.235 | 0.5388 | 2.169 | 0.0009 | 0.0009 | 16.318 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2592 | 0.5109 | 2.1302 | 0.0026 | 0.0017 | 23.16 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2269 | 0.4499 | 3.0463 | 0.0055 | 0.0036 | 27.848 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3122 | 0.7039 | 3.1849 | 0.0305 | 0.0256 | 30.527 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3091 | 1.706 | 18.179 | 0.0091 | 0.0065 | 14.696 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1853 | 1.5296 | 8.4029 | 0.0205 | 0.0158 | 14.65 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7719 | 1.0106 | 5.7097 | 0.0123 | 0.0097 | 15.111 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6286 | 0.804 | 3.6522 | 0.0124 | 0.0096 | 15.087 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3033 | 0.3942 | 2.1257 | 0.0033 | 0.0024 | 15.054 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.161 | 0.2331 | 2.9575 | 0.0029 | 0.002 | 15.109 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0861 | 0.1305 | 2.1191 | 0.0135 | 0.0105 | 15.078 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0428 | 0.885 | 2.0124 | 0.0004 | 0.0004 | 7.3767 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1262 | 2.5423 | 3.634 | 0.0007 | 0.0009 | 7.6005 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1217 | 2.4462 | 2.9326 | 0.0024 | 0.0012 | 7.559 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0704 | 1.4199 | 2.7566 | 0.001 | 0.0009 | 7.5639 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0998 | 2.0777 | 2.6843 | 0.0005 | 0.0005 | 7.4416 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.097 | 4.4922 | 5.4767 | 0.0049 | 0.0037 | 6.3714 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0853 | 3.8809 | 3.8502 | 0.0094 | 0.0032 | 6.5293 |
