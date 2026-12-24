# V0260 macro and micro comparison

Gaussian DMFT integrates observables over the predicted field law. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2. Each microscopic replica uses one rollout of B transitions per update (CUDA paths = 1, horizon = B). The R replicas evolve independently. Their average estimates the observables after the update.

Of 104 conditions, 102 have a paired checkpoint and 2 have none. The count with exactly one checkpoint is 1. Numerical failures affected 0 conditions.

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
| All conditions | 104 | 0.14285 (102) | 0.4115 (102) | 3.3182 (102) | 0.01425 (102) | 0.00825 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.15855 (16) | 0.5446 (16) | 2.2985 (16) | 0.02025 (16) | 0.015 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.19315 (20) | 0.68075 (20) | 2.8815 (20) | 0.0275 (20) | 0.01945 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.18685 (12) | 0.48275 (12) | 2.3567 (12) | 0.033 (12) | 0.0223 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.1078 (14) | 0.2869 (14) | 4.8258 (14) | 0.0039 (14) | 0.003 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.1095 (14) | 0.276 (14) | 4.9402 (14) | 0.0034 (14) | 0.00275 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.1388 (12) | 0.35025 (12) | 5.2341 (12) | 0.007 (12) | 0.00495 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.17945 (14) | 0.58595 (14) | 2.4825 (14) | 0.02125 (14) | 0.01555 (14) |

## Paired measurements by condition

[Atlas](V0260_all_conditions_atlas.png) · [All observables and event times](V0260_grid_all_conditions_metrics.csv) · [Contrast panels](V0260_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.115 | 0.2588 | 5.921 | 0.004 | 0.0034 | 15.935 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1243 | 0.3286 | 6.2618 | 0.0043 | 0.0029 | 15.977 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1046 | 0.2672 | 3.7389 | 0.0036 | 0.0021 | 15.202 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.072 | 0.2251 | 2.0655 | 0.0089 | 0.0052 | 12.394 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.128 | 0.4639 | 2.3234 | 0.0148 | 0.0119 | 22.929 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1924 | 0.4991 | 2.1227 | 0.0103 | 0.0081 | 23.02 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1361 | 0.3574 | 2.8174 | 0.0166 | 0.0126 | 26.785 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1245 | 0.3944 | 2.2736 | 0.0229 | 0.0135 | 24.43 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2222 | 1.006 | 2.5861 | 0.0739 | 0.0652 | 27.765 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1527 | 0.5953 | 2.0571 | 0.0388 | 0.0325 | 27.862 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2038 | 0.5901 | 1.7395 | 0.0471 | 0.0395 | 29.074 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.358 | 0.8814 | 2.5964 | 0.1196 | 0.0944 | 25.134 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2189 | 0.716 | 2.1366 | 0.0346 | 0.0212 | 27.934 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.189 | 0.7699 | 2.2533 | 0.0176 | 0.0197 | 27.962 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1731 | 1.271 | 2.1307 | 0.0597 | 0.0407 | 28.764 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1644 | 1.281 | 3.436 | 0.0384 | 0.0165 | 25.439 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0971 | 0.2315 | 5.586 | 0.0056 | 0.0047 | 15.558 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1682 | 0.3405 | 2.2946 | 0.0098 | 0.0075 | 23.368 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1444 | 0.5548 | 2.1143 | 0.0228 | 0.0196 | 28.094 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2028 | 0.608 | 1.9907 | 0.0816 | 0.0712 | 28.049 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0873 | 0.232 | 5.4202 | 0.0085 | 0.007 | 15.181 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1606 | 0.521 | 1.9502 | 0.038 | 0.032 | 21.716 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1275 | 0.8524 | 2.0433 | 0.0449 | 0.0344 | 25.818 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2547 | 0.7357 | 2.6242 | 0.018 | 0.0123 | 26.171 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1024 | 0.2594 | 5.9553 | 0.0025 | 0.0013 | 16.362 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1835 | 0.5193 | 2.5213 | 0.0201 | 0.0088 | 23.274 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2048 | 0.9929 | 2.928 | 0.0355 | 0.0227 | 28.498 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3434 | 1.3909 | 2.1657 | 0.0452 | 0.0397 | 28.426 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1135 | 0.273 | 4.0416 | 0.0041 | 0.0024 | 16.921 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1411 | 0.6258 | 2.835 | 0.0314 | 0.0116 | 25.049 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2969 | 2.3424 | 3.8341 | 0.0223 | 0.0193 | 29.952 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2265 | 1.7281 | 2.5015 | 0.0236 | 0.0187 | 30.279 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 869 | 4 | 18 | micro half split | 1.0406 | 1.4603 | 27.498 | 0.1716 | 0.0694 | 34.787 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 731 | 3 | 15 | micro half split | 0.3463 | 1.2277 | 10.504 | 0.4845 | 0.2707 | 34.638 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 452 | 2 | 10 | micro half split | 0.3045 | 2.3732 | 4.243 | 0.277 | 0.1531 | 50.082 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 483 | 2 | 10 | micro half split | 0.4514 | 3.0292 | 4.735 | 0.6872 | 0.5424 | 50.348 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1925 | 0.4747 | 2.3752 | 0.0224 | 0.0122 | 23.541 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1234 | 0.3614 | 2.591 | 0.0319 | 0.0187 | 23.453 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2275 | 0.4908 | 2.2871 | 0.0143 | 0.0057 | 27.692 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1603 | 0.5394 | 1.7307 | 0.0523 | 0.0552 | 25.477 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2398 | 0.4658 | 2.624 | 0.0273 | 0.019 | 23.981 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.174 | 0.3786 | 2.4532 | 0.0377 | 0.0255 | 23.835 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1913 | 0.5606 | 2.3551 | 0.0274 | 0.0191 | 27.972 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2116 | 0.7197 | 2.3583 | 0.0506 | 0.037 | 25.803 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.147 | 0.371 | 2.084 | 0.0484 | 0.0435 | 24.793 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1824 | 0.5879 | 2.4484 | 0.0246 | 0.0146 | 25.019 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2065 | 0.5476 | 1.9628 | 0.0341 | 0.0425 | 29.302 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1126 | 0.2048 | 1.3881 | 0.0961 | 0.0727 | 28.109 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1157 | 0.29 | 7.8433 | 0.002 | 0.0011 | 15.878 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1188 | 0.3056 | 6.924 | 0.0035 | 0.0024 | 16.192 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1092 | 0.3001 | 5.994 | 0.0019 | 0.0009 | 16.397 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1131 | 0.2591 | 5.6286 | 0.0073 | 0.0055 | 16.461 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1055 | 0.2863 | 5.0613 | 0.0054 | 0.0038 | 16.524 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0983 | 0.257 | 4.992 | 0.0088 | 0.0067 | 16.617 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1138 | 0.2517 | 4.2597 | 0.0078 | 0.0063 | 16.752 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1285 | 0.2875 | 3.9362 | 0.0049 | 0.004 | 16.869 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1104 | 0.4228 | 9.6134 | 0.0043 | 0.0043 | 13.937 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.0846 | 0.339 | 3.7145 | 0.0045 | 0.0036 | 13.734 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1019 | 0.3315 | 4.0986 | 0.0026 | 0.0019 | 15.252 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1064 | 0.2587 | 4.5697 | 0.0021 | 0.0012 | 15.919 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.0937 | 0.2263 | 4.6596 | 0.0024 | 0.0016 | 12.47 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0628 | 0.181 | 4.4262 | 0.0016 | 0.0006 | 9.104 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.1046 | 0.2485 | 4.9384 | 0.0032 | 0.0028 | 16.18 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.103 | 0.2477 | 5.2683 | 0.002 | 0.0009 | 16.235 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1245 | 0.2948 | 4.942 | 0.0068 | 0.0053 | 16.231 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1065 | 0.2664 | 4.9335 | 0.0037 | 0.0024 | 16.365 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1173 | 0.3113 | 4.6196 | 0.0053 | 0.0039 | 16.585 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1165 | 0.3123 | 4.2978 | 0.0035 | 0.0027 | 17.005 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1125 | 0.2832 | 4.2122 | 0.0038 | 0.0033 | 17.619 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1567 | 0.3394 | 3.5404 | 0.0052 | 0.0021 | 19.159 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1339 | 0.2688 | 4.0366 | 0.0108 | 0.0076 | 16.962 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0939 | 0.263 | 5.0419 | 0.0022 | 0.0012 | 15.619 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0936 | 0.2359 | 5.3751 | 0.0033 | 0.0031 | 14.82 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1171 | 0.3662 | 5.4807 | 0.0027 | 0.0027 | 14.463 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0978 | 0.2631 | 7.1892 | 0.0028 | 0.0034 | 14.725 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | micro half split | 0.0636 | 0.9603 | 78.561 | 0.0003 | 0 | 6.3622 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0967 | 0.2356 | 5.6786 | 0.0003 | 0.0003 | 14.969 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0961 | 0.2336 | 5.5668 | 0.0028 | 0.0022 | 15.111 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1197 | 0.2814 | 5.3634 | 0.0028 | 0.002 | 15.501 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1032 | 0.2683 | 5.1177 | 0.0064 | 0.0048 | 16.201 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1256 | 0.3352 | 5.3505 | 0.0038 | 0.0025 | 17.707 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.152 | 0.3404 | 6.873 | 0.0076 | 0.0059 | 20.992 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1995 | 0.5762 | 8.5831 | 0.0078 | 0.0051 | 25.371 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0762 | 0.4518 | 2.3069 | 0.0036 | 0.0028 | 10.71 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.163 | 0.3601 | 1.9703 | 0.0105 | 0.0084 | 17.127 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2175 | 0.4316 | 1.9503 | 0.022 | 0.021 | 24.137 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2175 | 0.468 | 2.4307 | 0.0597 | 0.0304 | 29.036 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3188 | 0.5875 | 3.2004 | 0.1151 | 0.126 | 31.93 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3533 | 1.7543 | 16.217 | 0.0338 | 0.0246 | 15.571 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1951 | 1.5354 | 7.7185 | 0.0312 | 0.0246 | 15.495 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7846 | 1.0158 | 5.1149 | 0.0176 | 0.0139 | 15.941 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6322 | 0.8059 | 3.2005 | 0.0184 | 0.0149 | 15.946 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.308 | 0.4022 | 1.8616 | 0.0058 | 0.0044 | 15.913 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1614 | 0.2074 | 2.2848 | 0.0031 | 0.0021 | 15.959 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0908 | 0.1348 | 1.4489 | 0.0068 | 0.0053 | 15.923 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1413 | 0.4208 | 2.4335 | 0.0142 | 0.0066 | 23.093 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1813 | 0.5427 | 2.2448 | 0.0241 | 0.0162 | 23.629 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1665 | 0.5681 | 2.9254 | 0.018 | 0.0131 | 23.831 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1776 | 0.4967 | 1.9063 | 0.0428 | 0.0303 | 24.151 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1734 | 0.6038 | 2.5883 | 0.0288 | 0.0195 | 24.142 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.3943 | 1.2288 | 2.5315 | 0.0275 | 0.0214 | 30.408 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1384 | 0.7188 | 1.3696 | 0.0344 | 0.0344 | 30.886 |
