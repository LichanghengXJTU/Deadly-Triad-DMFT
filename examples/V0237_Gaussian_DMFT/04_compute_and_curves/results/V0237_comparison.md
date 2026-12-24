# V0237 macro and micro comparison

Gaussian DMFT integrates observables over the predicted field law. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2.

Of 104 conditions, 101 have a paired checkpoint and 3 have none. The count with exactly one checkpoint is 4. Numerical failures affected 0 conditions.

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
| All conditions | 104 | 0.2397 (101) | 0.5524 (101) | 3.8666 (101) | 0.2368 (101) | 0.2094 (101) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.35115 (16) | 0.934 (16) | 2.7629 (16) | 0.8862 (16) | 0.7386 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.29625 (20) | 1.3534 (20) | 4.0198 (20) | 0.42985 (20) | 0.21905 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.38045 (12) | 0.78485 (12) | 2.0435 (12) | 0.816 (12) | 0.81745 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.1265 (14) | 0.2838 (14) | 5.3784 (14) | 0.12315 (14) | 0.14705 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.125 (13) | 0.3068 (13) | 5.1124 (13) | 0.0844 (13) | 0.1057 (13) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.1684 (12) | 0.4182 (12) | 5.1965 (12) | 0.14875 (12) | 0.1938 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.37905 (14) | 0.77005 (14) | 2.1074 (14) | 0.26925 (14) | 0.1675 (14) |

## Paired measurements by condition

[Atlas](V0237_all_conditions_atlas.png) · [All observables and event times](V0237_grid_all_conditions_metrics.csv) · [Contrast panels](V0237_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1186 | 0.2619 | 6.1707 | 0.0545 | 0.061 | 18.626 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.113 | 0.2752 | 6.0166 | 0.0332 | 0.0711 | 18.713 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0907 | 0.2403 | 3.4774 | 0.0965 | 0.1028 | 17.84 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.065 | 0.1896 | 2.8199 | 0.0618 | 0.0735 | 14.37 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3311 | 0.5356 | 1.6088 | 0.8126 | 0.8417 | 60.805 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5899 | 0.9524 | 2.4942 | 1.2251 | 0.9952 | 61.362 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4552 | 0.8736 | 1.6466 | 1.1347 | 1.316 | 76.945 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6854 | 0.9156 | 1.6443 | 1.3144 | 1.3451 | 81.289 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3044 | 0.9143 | 2.452 | 0.4499 | 0.5586 | 80.695 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5699 | 1.8097 | 2.18 | 0.1328 | 0.1279 | 81.43 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3482 | 1.0247 | 2.7059 | 1.1799 | 0.9045 | 87.802 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4946 | 1.2661 | 3.5909 | 1.3859 | 0.6355 | 79.562 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3531 | 1.0017 | 2.5014 | 0.9598 | 0.9046 | 79.363 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5616 | 1.3664 | 2.845 | 0.7664 | 0.6054 | 79.371 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6075 | 2.0324 | 4.006 | 1.3829 | 1.0971 | 84.714 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3492 | 1.1918 | 3.131 | 2.2702 | 1.4422 | 78.433 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.123 | 0.3093 | 5.4279 | 0.1089 | 0.1403 | 18.36 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2397 | 0.5148 | 1.3164 | 0.6142 | 0.4066 | 63.66 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2703 | 0.8865 | 4.4273 | 0.6764 | 0.4138 | 88.947 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.5333 | 1.507 | 3.6598 | 0.0736 | 0.0992 | 89.16 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1177 | 0.3276 | 4.8403 | 0.1001 | 0.135 | 17.934 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3222 | 0.5524 | 2.0139 | 0.6255 | 0.9163 | 62.793 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.252 | 2.6376 | 3.034 | 0.6704 | 0.4064 | 88.915 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.7275 | 2.5126 | 2.1989 | 0.1185 | 0.0434 | 87.977 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1192 | 0.2779 | 6.0155 | 0.1221 | 0.1533 | 19.047 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5717 | 0.9374 | 2.0598 | 0.7723 | 0.541 | 61.626 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4698 | 1.2398 | 2.6396 | 0.6224 | 0.4141 | 80.954 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3679 | 1.4669 | 2.9129 | 0.821 | 0.6172 | 78.882 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1122 | 0.2618 | 4.3797 | 0.0881 | 0.1615 | 19.633 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3437 | 0.5566 | 2.417 | 1.9119 | 1.5654 | 67.472 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7968 | 2.5348 | 4.4943 | 0.3848 | 0.3577 | 98.915 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7481 | 1.9541 | 2.7842 | 0.4336 | 0.2766 | 95.14 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 21 | 1 | 1 | micro half split | 0.1878 | 1.5819 | 5.0505 | 0.0023 | 0 | 23.823 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 27 | 1 | 1 | gaussian pole | 0.2372 | 4.4799 | 8.1993 | 0.1146 | 0 | 23.796 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 1 | 1 | 1 | gaussian pole | 0.1404 | 6.8925 | 7.6396 | 0.7695 | 0 | 21.084 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 49 | 1 | 1 | gaussian pole | 0.1525 | 7.6692 | 11.325 | 0.4261 | 0 | 14.574 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3058 | 0.5558 | 1.834 | 0.7338 | 0.6192 | 62.548 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3159 | 0.5251 | 2.5461 | 0.7382 | 0.7061 | 62.904 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4492 | 0.7918 | 1.7092 | 3.2879 | 2.6568 | 78.911 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3653 | 0.6699 | 1.4775 | 1.7348 | 1.0762 | 83.87 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3367 | 0.9006 | 2.2566 | 0.3562 | 0.5566 | 63.858 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3956 | 0.7779 | 2.1725 | 0.4095 | 0.5727 | 63.682 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4129 | 0.9183 | 2.2814 | 0.9479 | 1.1383 | 80.626 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6325 | 0.865 | 1.8412 | 0.8938 | 1.1662 | 85.855 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3472 | 0.595 | 2.265 | 0.4698 | 0.5234 | 67.344 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5644 | 0.7926 | 1.9146 | 1.0342 | 1.4932 | 67.092 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.8456 | 1.2716 | 2.697 | 0.4519 | 0.1352 | 86.653 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3369 | 0.5909 | 1.7601 | 1.1021 | 0.9288 | 92.552 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1693 | 0.3374 | 7.6605 | 0.0785 | 0.0948 | 18.493 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1146 | 0.2617 | 6.715 | 0.0022 | 0.0589 | 18.802 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.115 | 0.2383 | 5.9284 | 0.0744 | 0.0884 | 19.085 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.113 | 0.2707 | 5.7042 | 0.2188 | 0.2054 | 19.173 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1244 | 0.2833 | 5.4195 | 0.245 | 0.2591 | 19.213 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1346 | 0.4041 | 5.3245 | 0.1678 | 0.1623 | 19.294 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1233 | 0.2743 | 4.3839 | 0.1982 | 0.2167 | 19.53 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1286 | 0.2955 | 4.3185 | 0.2368 | 0.2688 | 19.756 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1742 | 0.4818 | 13.852 | 0.5114 | 0.554 | 21.267 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1372 | 0.4916 | 6.2722 | 0.549 | 0.6066 | 20.785 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1312 | 0.3154 | 4.8832 | 0.0453 | 0.1318 | 20.151 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1315 | 0.2843 | 5.3373 | 0.0665 | 0.0318 | 18.581 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1065 | 0.2234 | 4.5233 | 0.0234 | 0.0201 | 13.219 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0711 | 0.188 | 4.4096 | 0.0091 | 0.0023 | 9.3822 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.1289 | 0.3068 | 5.2072 | 0.081 | 0.1057 | 18.939 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.1547 | 0.3407 | 5.0058 | 0.1164 | 0.1234 | 18.985 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1687 | 0.3405 | 5.149 | 0.279 | 0.2531 | 18.983 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1134 | 0.2658 | 5.1124 | 0.034 | 0.0593 | 19.106 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1846 | 0.3928 | 5.3023 | 0.0844 | 0.1342 | 19.313 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1229 | 0.2871 | 5.0173 | 0.1293 | 0.1018 | 19.689 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.125 | 0.3712 | 4.6585 | 0.173 | 0.1891 | 20.364 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1617 | 0.3265 | 4.0154 | 0.104 | 0.2185 | 21.599 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1322 | 0.3313 | 4.4168 | 0.0121 | 0.0172 | 19.567 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.113 | 0.2349 | 5.0892 | 0.0953 | 0.1262 | 18.193 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1067 | 0.2639 | 5.1404 | 0.0604 | 0.084 | 17.465 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.114 | 0.26 | 5.3799 | 0.0225 | 0.0414 | 17.054 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1078 | 0.2675 | 7.3052 | 0.0074 | 0.0164 | 17.25 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | micro half split | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1181 | 0.2372 | 6.1862 | 0.001 | 0.0009 | 17.672 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.135 | 0.3191 | 5.9109 | 0.0158 | 0.0121 | 17.772 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1143 | 0.3016 | 5.2469 | 0.009 | 0.0178 | 18.222 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.133 | 0.2763 | 5.1461 | 0.188 | 0.1753 | 18.937 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.124 | 0.2749 | 5.389 | 0.3617 | 0.2996 | 20.454 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1525 | 0.4063 | 6.9561 | 0.0301 | 0.1782 | 23.509 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1843 | 0.4301 | 7.8302 | 0.1483 | 0.3711 | 27.33 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3016 | 0.8645 | 1.6866 | 0.0466 | 0.0536 | 37.177 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3052 | 0.6068 | 1.48 | 0.1492 | 0.2094 | 51.187 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4752 | 0.7103 | 2.373 | 0.6061 | 0.7281 | 64.995 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4234 | 0.6026 | 2.3874 | 2.1118 | 2.2242 | 69.831 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1458 | 1.3946 | 3.4724 | 9.8533 | 8.7692 | 71.294 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3486 | 1.7682 | 18.359 | 0.0467 | 0.0792 | 18.269 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1967 | 1.5544 | 8.6142 | 0.0414 | 0.0436 | 18.202 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7939 | 1.0273 | 5.6273 | 0.085 | 0.0852 | 18.633 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6263 | 0.7971 | 3.8666 | 0.0293 | 0.0187 | 18.628 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.309 | 0.4223 | 2.1706 | 0.0804 | 0.1026 | 18.597 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1631 | 0.251 | 1.6965 | 0.1239 | 0.1467 | 18.681 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0866 | 0.1768 | 2.2354 | 0.0063 | 0.0693 | 18.629 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4228 | 0.9371 | 1.9442 | 1.7574 | 1.5515 | 62.941 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.3149 | 0.743 | 1.9392 | 0.7063 | 1.1412 | 64.666 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2183 | 0.482 | 1.6928 | 4.425 | 3.7252 | 64.061 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.3968 | 0.5722 | 1.6313 | 1.1754 | 0.5755 | 65.174 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.212 | 0.4175 | 1.3478 | 1.6041 | 1.3634 | 64.745 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4597 | 1.391 | 2.9377 | 0.4146 | 0.4529 | 98.175 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.3613 | 1.2544 | 2.0442 | 0.755 | 0.1883 | 101.05 |
