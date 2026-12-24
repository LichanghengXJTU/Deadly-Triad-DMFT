# V0262 macro and micro comparison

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
| All conditions | 104 | 0.14775 (102) | 0.41505 (102) | 3.7285 (102) | 0.0107 (102) | 0.00725 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.1697 (16) | 0.56875 (16) | 2.6639 (16) | 0.05085 (16) | 0.02145 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.19135 (20) | 0.6852 (20) | 3.459 (20) | 0.04535 (20) | 0.02995 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.1866 (12) | 0.50215 (12) | 2.349 (12) | 0.0612 (12) | 0.03005 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.1082 (14) | 0.28795 (14) | 4.8195 (14) | 0.00405 (14) | 0.00315 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.11025 (14) | 0.2777 (14) | 4.9284 (14) | 0.00315 (14) | 0.0027 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.139 (12) | 0.3433 (12) | 5.2304 (12) | 0.00515 (12) | 0.004 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.17445 (14) | 0.58855 (14) | 2.451 (14) | 0.01975 (14) | 0.0143 (14) |

## Paired measurements by condition

[Atlas](V0262_all_conditions_atlas.png) · [All observables and event times](V0262_grid_all_conditions_metrics.csv) · [Contrast panels](V0262_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1155 | 0.2593 | 5.9179 | 0.004 | 0.0034 | 15.95 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1243 | 0.3281 | 6.2685 | 0.0042 | 0.0028 | 15.993 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1046 | 0.2673 | 3.7338 | 0.0036 | 0.0021 | 15.218 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0722 | 0.2253 | 2.0435 | 0.0088 | 0.0051 | 12.415 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1298 | 0.4678 | 2.2269 | 0.0074 | 0.0056 | 22.384 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.191 | 0.495 | 2.0588 | 0.0125 | 0.0057 | 22.472 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1308 | 0.3376 | 2.7146 | 0.0169 | 0.0097 | 26.36 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1313 | 0.404 | 2.489 | 0.128 | 0.0458 | 24.043 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2349 | 1.0971 | 3.0922 | 0.1852 | 0.1394 | 28.945 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1633 | 0.6425 | 2.6133 | 0.1422 | 0.0855 | 29.099 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2246 | 0.7067 | 2.9054 | 0.0696 | 0.0252 | 29.814 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3603 | 0.8927 | 3.8041 | 0.4549 | 0.3119 | 26.874 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2228 | 0.7673 | 2.3987 | 0.0867 | 0.0458 | 28.765 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1949 | 0.786 | 2.5376 | 0.0438 | 0.0177 | 28.829 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1795 | 1.2817 | 2.476 | 0.0579 | 0.0341 | 29.156 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1761 | 1.2987 | 4.0348 | 0.1777 | 0.0824 | 26.634 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0972 | 0.2317 | 5.5784 | 0.0055 | 0.0047 | 15.569 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1611 | 0.3237 | 2.2032 | 0.0102 | 0.0081 | 22.824 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1452 | 0.5712 | 2.2871 | 0.0399 | 0.0131 | 28.463 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2089 | 0.6185 | 2.0727 | 0.0733 | 0.0678 | 28.37 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0874 | 0.2323 | 5.4133 | 0.0084 | 0.007 | 15.191 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1551 | 0.5132 | 1.8991 | 0.0343 | 0.0287 | 21.53 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1311 | 0.8602 | 2.0747 | 0.0508 | 0.0384 | 25.973 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2554 | 0.7397 | 2.6588 | 0.0183 | 0.0121 | 26.311 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1025 | 0.2589 | 5.9501 | 0.0025 | 0.0013 | 16.39 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1755 | 0.5156 | 2.4497 | 0.0745 | 0.0441 | 22.818 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2072 | 1.1118 | 4.0459 | 0.2531 | 0.1466 | 30.263 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3492 | 1.4073 | 2.5426 | 0.0848 | 0.0552 | 29.448 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1136 | 0.2736 | 4.0255 | 0.0042 | 0.0025 | 16.962 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1389 | 0.6307 | 2.9415 | 0.0222 | 0.0192 | 25.302 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3077 | 2.3674 | 3.9766 | 0.0509 | 0.0312 | 30.681 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2268 | 1.7351 | 2.5673 | 0.0336 | 0.0148 | 30.532 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 637 | 3 | 13 | micro half split | 0.5257 | 1.0945 | 16.357 | 0.1478 | 0.0682 | 33.987 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 692 | 3 | 14 | micro half split | 0.239 | 1.4476 | 10.52 | 2.7948 | 2.4005 | 37.762 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 468 | 2 | 10 | micro half split | 0.3766 | 3.5844 | 24.435 | 3.9409 | 3.2428 | 61.993 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 495 | 2 | 10 | micro half split | 0.4185 | 3.3399 | 5.8427 | 3.2584 | 2.7828 | 54.59 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1879 | 0.4804 | 2.3449 | 0.0163 | 0.0099 | 23.112 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1166 | 0.3555 | 2.5637 | 0.0486 | 0.0276 | 23.01 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2317 | 0.4948 | 2.2583 | 0.0543 | 0.0263 | 27.356 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.159 | 0.5376 | 1.6246 | 0.1894 | 0.0748 | 25.193 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2423 | 0.4703 | 2.5323 | 0.0107 | 0.004 | 23.576 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1708 | 0.387 | 2.471 | 0.0108 | 0.0083 | 23.422 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1936 | 0.5653 | 2.3131 | 0.0681 | 0.0325 | 27.662 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2149 | 0.7252 | 2.3556 | 0.0966 | 0.0493 | 25.538 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1534 | 0.5095 | 2.3531 | 0.0709 | 0.0575 | 25.038 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1853 | 0.5971 | 2.4908 | 0.0267 | 0.0183 | 25.274 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.206 | 0.5576 | 2.0233 | 0.0927 | 0.0814 | 29.498 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1121 | 0.2056 | 1.5008 | 0.1509 | 0.1022 | 28.319 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1154 | 0.2887 | 7.8826 | 0.002 | 0.0011 | 15.897 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1191 | 0.3067 | 6.9311 | 0.0036 | 0.0025 | 16.217 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1096 | 0.3023 | 5.99 | 0.002 | 0.0009 | 16.426 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.113 | 0.259 | 5.624 | 0.0073 | 0.0055 | 16.492 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1057 | 0.2872 | 5.0523 | 0.0056 | 0.004 | 16.555 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0976 | 0.2542 | 4.9819 | 0.0085 | 0.0065 | 16.649 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1143 | 0.2533 | 4.247 | 0.0077 | 0.0063 | 16.788 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1299 | 0.2892 | 3.9348 | 0.005 | 0.0041 | 16.908 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1105 | 0.4244 | 9.6396 | 0.0045 | 0.0045 | 13.99 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.0846 | 0.3385 | 3.7231 | 0.0046 | 0.0038 | 13.742 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1016 | 0.3298 | 4.097 | 0.0027 | 0.002 | 15.268 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1068 | 0.2594 | 4.56 | 0.0022 | 0.0014 | 15.942 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.0935 | 0.2262 | 4.6572 | 0.0025 | 0.0017 | 12.487 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0627 | 0.181 | 4.4153 | 0.0015 | 0.0006 | 9.1152 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.1047 | 0.2487 | 4.9264 | 0.0032 | 0.0028 | 16.195 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.103 | 0.2477 | 5.2567 | 0.002 | 0.0008 | 16.251 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1244 | 0.2942 | 4.9303 | 0.0067 | 0.0052 | 16.253 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1068 | 0.2687 | 4.9087 | 0.0037 | 0.0024 | 16.401 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1177 | 0.3124 | 4.6122 | 0.0054 | 0.004 | 16.649 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1151 | 0.3113 | 4.2852 | 0.0031 | 0.0024 | 17.116 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1137 | 0.2867 | 4.2401 | 0.003 | 0.0026 | 17.815 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1564 | 0.3396 | 3.536 | 0.0054 | 0.0022 | 19.195 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1337 | 0.2687 | 4.0223 | 0.0107 | 0.0075 | 16.985 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0938 | 0.263 | 5.0319 | 0.0023 | 0.0013 | 15.633 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0938 | 0.2361 | 5.3659 | 0.0033 | 0.0031 | 14.829 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1176 | 0.367 | 5.4825 | 0.0028 | 0.0028 | 14.469 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0978 | 0.263 | 7.1982 | 0.0029 | 0.0034 | 14.73 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | micro half split | 0.0636 | 0.9605 | 78.507 | 0.0003 | 0 | 6.3638 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0967 | 0.2355 | 5.6788 | 0.0004 | 0.0003 | 14.969 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.096 | 0.2335 | 5.5637 | 0.0027 | 0.0022 | 15.112 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.12 | 0.2818 | 5.3552 | 0.0027 | 0.002 | 15.509 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1029 | 0.268 | 5.1106 | 0.0064 | 0.0047 | 16.222 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1258 | 0.3377 | 5.3503 | 0.0039 | 0.0027 | 17.748 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1522 | 0.3409 | 6.8528 | 0.0077 | 0.0063 | 21.049 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2029 | 0.5961 | 8.6646 | 0.0092 | 0.0063 | 25.449 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0735 | 0.4448 | 2.2162 | 0.0019 | 0.0016 | 10.405 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1598 | 0.3457 | 1.8513 | 0.0034 | 0.0033 | 16.706 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.217 | 0.4299 | 1.8357 | 0.0214 | 0.0125 | 23.677 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2137 | 0.4586 | 2.453 | 0.2825 | 0.1429 | 28.516 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.353 | 0.6202 | 3.6743 | 0.7485 | 0.3955 | 31.435 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3537 | 1.755 | 16.18 | 0.0339 | 0.0248 | 15.588 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1949 | 1.5351 | 7.7093 | 0.0312 | 0.0246 | 15.511 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7846 | 1.0156 | 5.1074 | 0.0176 | 0.0138 | 15.958 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6322 | 0.8058 | 3.1978 | 0.0183 | 0.0148 | 15.963 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.308 | 0.4023 | 1.871 | 0.0057 | 0.0044 | 15.93 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1613 | 0.2072 | 2.3023 | 0.0032 | 0.0022 | 15.975 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0909 | 0.1344 | 1.4492 | 0.0069 | 0.0055 | 15.94 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.13 | 0.4057 | 2.3788 | 0.0086 | 0.0038 | 22.622 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1732 | 0.5365 | 2.198 | 0.0136 | 0.01 | 23.23 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1666 | 0.5705 | 2.8992 | 0.0212 | 0.0149 | 23.398 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1757 | 0.4951 | 1.8618 | 0.0452 | 0.0292 | 23.742 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1717 | 0.6066 | 2.5233 | 0.0212 | 0.0079 | 23.711 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4058 | 1.2541 | 2.8642 | 0.1858 | 0.1099 | 31.077 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1503 | 0.7473 | 1.7528 | 0.2448 | 0.1096 | 31.632 |
