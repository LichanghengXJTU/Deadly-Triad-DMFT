# V0239 macro and micro comparison

Gaussian DMFT integrates observables over the predicted field law. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2.

Of 104 conditions, 101 have a paired checkpoint and 3 have none. The count with exactly one checkpoint is 3. Numerical failures affected 0 conditions.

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
| All conditions | 104 | 0.2653 (101) | 0.5504 (101) | 3.471 (101) | 0.0865 (101) | 0.0526 (101) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.3407 (16) | 0.9024 (16) | 2.4785 (16) | 0.15775 (16) | 0.1106 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.30915 (20) | 1.2045 (20) | 3.3834 (20) | 0.11145 (20) | 0.07305 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.37665 (12) | 0.77385 (12) | 2.2511 (12) | 0.5655 (12) | 0.3718 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.1272 (14) | 0.2837 (14) | 5.3857 (14) | 0.01865 (14) | 0.0127 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.1223 (13) | 0.3071 (13) | 5.1082 (13) | 0.0341 (13) | 0.0253 (13) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.1678 (12) | 0.41475 (12) | 5.18 (12) | 0.07485 (12) | 0.04585 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.3614 (14) | 0.76005 (14) | 2.2196 (14) | 0.157 (14) | 0.1209 (14) |

## Paired measurements by condition

[Atlas](V0239_all_conditions_atlas.png) · [All observables and event times](V0239_grid_all_conditions_metrics.csv) · [Contrast panels](V0239_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1183 | 0.2616 | 6.1473 | 0.0523 | 0.038 | 18.612 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.113 | 0.2758 | 5.9806 | 0.046 | 0.0334 | 18.697 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0911 | 0.2404 | 3.471 | 0.0232 | 0.0186 | 17.829 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0654 | 0.19 | 2.9018 | 0.0289 | 0.0181 | 14.362 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3224 | 0.5504 | 1.8976 | 0.2851 | 0.2221 | 61.027 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5491 | 0.9118 | 2.6647 | 0.1873 | 0.1357 | 61.584 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4689 | 0.893 | 1.773 | 0.5531 | 0.3999 | 77.097 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6457 | 0.8771 | 1.7085 | 0.9022 | 0.6406 | 81.363 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3071 | 0.8854 | 1.621 | 0.2398 | 0.1557 | 81.025 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5573 | 1.74 | 2.0897 | 0.1656 | 0.1101 | 81.392 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3343 | 0.9888 | 1.7077 | 0.2964 | 0.2363 | 87.879 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5768 | 1.3923 | 3.1855 | 1.181 | 0.8519 | 79.391 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3458 | 0.9902 | 2.5987 | 0.0931 | 0.0551 | 79.044 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5622 | 1.342 | 2.3583 | 0.1496 | 0.1111 | 79.366 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5999 | 2.018 | 3.2455 | 0.1138 | 0.0691 | 84.978 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3356 | 1.1657 | 2.2697 | 0.1499 | 0.0798 | 78.774 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.123 | 0.3092 | 5.4328 | 0.0382 | 0.0302 | 18.35 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2795 | 0.5659 | 1.6128 | 0.0946 | 0.0654 | 63.842 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2653 | 0.88 | 4.1253 | 0.063 | 0.0506 | 89.11 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.5166 | 1.4779 | 3.2991 | 0.0115 | 0.0048 | 89.279 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1174 | 0.3274 | 4.8545 | 0.021 | 0.0162 | 17.923 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3184 | 0.5488 | 2.021 | 0.1968 | 0.1527 | 62.848 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.1981 | 2.5547 | 2.6874 | 0.0583 | 0.04 | 89.078 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.7219 | 2.4989 | 2.1294 | 0.0288 | 0.0216 | 87.875 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1192 | 0.2765 | 5.9809 | 0.0083 | 0.0047 | 19.024 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.57 | 0.9335 | 2.262 | 0.5905 | 0.4287 | 61.853 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3015 | 0.9014 | 2.4229 | 0.0696 | 0.0456 | 80.473 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4164 | 1.4754 | 2.3568 | 0.2267 | 0.1544 | 78.998 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1122 | 0.2614 | 4.4023 | 0.1729 | 0.1137 | 19.601 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3168 | 0.5092 | 2.4469 | 0.1283 | 0.0807 | 67.549 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6872 | 2.353 | 3.4677 | 0.2097 | 0.1345 | 99.452 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7352 | 1.9255 | 2.4877 | 0.0364 | 0.0166 | 95.437 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 515 | 3 | 11 | gaussian pole | 2.9688 | 3.4301 | 66.745 | 15.647 | 10.36 | 44.891 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 122 | 1 | 3 | gaussian pole | 0.1342 | 2.5376 | 6.2678 | 6.7866 | 5.9341 | 16.31 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 126 | 1 | 3 | gaussian pole | 0.0992 | 4.8941 | 6.4692 | 1.3878 | 1.6571 | 12.541 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 127 | 1 | 3 | gaussian pole | 0.1107 | 5.5719 | 7.9026 | 2.2435 | 1.9873 | 12.555 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3171 | 0.568 | 2.1717 | 0.3553 | 0.2378 | 62.781 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3181 | 0.5246 | 2.524 | 0.1248 | 0.0782 | 63.113 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4757 | 0.8107 | 1.802 | 0.5791 | 0.4344 | 79.073 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3143 | 0.6179 | 1.5611 | 2.6825 | 1.9356 | 84.014 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3204 | 0.8835 | 2.3514 | 0.0966 | 0.0625 | 64.115 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4038 | 0.7824 | 2.3654 | 0.5131 | 0.3492 | 63.876 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4659 | 0.9525 | 2.2578 | 0.5519 | 0.3598 | 80.779 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5887 | 0.8112 | 2.2445 | 1.4185 | 1.056 | 85.954 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3495 | 0.5785 | 2.3562 | 0.4874 | 0.3277 | 67.385 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5481 | 0.7653 | 1.8533 | 0.5933 | 0.3838 | 67.128 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.8651 | 1.2845 | 2.7447 | 0.7611 | 0.4861 | 86.769 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3159 | 0.5598 | 1.9863 | 2.3134 | 1.5369 | 92.756 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1697 | 0.3376 | 7.596 | 0.0154 | 0.0101 | 18.475 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1145 | 0.2619 | 6.6706 | 0.008 | 0.0052 | 18.783 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1149 | 0.2383 | 5.8779 | 0.0301 | 0.0218 | 19.061 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1132 | 0.2693 | 5.6896 | 0.021 | 0.0139 | 19.15 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1252 | 0.2838 | 5.4027 | 0.0219 | 0.0136 | 19.188 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1358 | 0.4074 | 5.3442 | 0.0154 | 0.0098 | 19.27 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1241 | 0.275 | 4.3853 | 0.0368 | 0.0262 | 19.502 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1292 | 0.2952 | 4.286 | 0.0089 | 0.0052 | 19.729 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.177 | 0.4846 | 16.639 | 0.3213 | 0.2423 | 21.343 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1356 | 0.4854 | 6.6548 | 0.0253 | 0.0204 | 20.833 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.131 | 0.3165 | 4.8466 | 0.0163 | 0.0118 | 20.151 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.131 | 0.2836 | 5.3687 | 0.1041 | 0.0751 | 18.562 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1071 | 0.224 | 4.5392 | 0.0034 | 0.0013 | 13.203 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0711 | 0.1881 | 4.4217 | 0.0021 | 0.0007 | 9.371 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.1291 | 0.3071 | 5.2048 | 0.0116 | 0.0067 | 18.926 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.1559 | 0.3414 | 4.9927 | 0.0085 | 0.0059 | 18.972 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1689 | 0.3412 | 5.1258 | 0.0108 | 0.0075 | 18.965 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1134 | 0.2652 | 5.1082 | 0.0865 | 0.0624 | 19.076 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1857 | 0.3908 | 5.2777 | 0.0447 | 0.0301 | 19.266 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1219 | 0.2823 | 5.0047 | 0.0357 | 0.0253 | 19.604 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1223 | 0.3591 | 4.6183 | 0.0155 | 0.0123 | 20.214 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1613 | 0.3264 | 4.1079 | 0.0476 | 0.0264 | 21.59 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1329 | 0.3315 | 4.3896 | 0.0606 | 0.0379 | 19.552 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1131 | 0.2348 | 5.0901 | 0.0407 | 0.0299 | 18.18 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1063 | 0.2632 | 5.1371 | 0.0341 | 0.0293 | 17.456 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1144 | 0.2604 | 5.3865 | 0.0204 | 0.0186 | 17.05 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1078 | 0.2676 | 7.2655 | 0.0058 | 0.0062 | 17.255 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | micro half split | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.118 | 0.2372 | 6.1848 | 0.0005 | 0.0004 | 17.672 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1353 | 0.3194 | 5.8959 | 0.0039 | 0.003 | 17.772 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1144 | 0.3018 | 5.2311 | 0.0347 | 0.0256 | 18.217 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1334 | 0.276 | 5.129 | 0.0043 | 0.0034 | 18.918 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1234 | 0.2738 | 5.3872 | 0.0573 | 0.0391 | 20.412 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1511 | 0.3985 | 6.9835 | 0.1048 | 0.0526 | 23.444 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1845 | 0.431 | 7.874 | 0.1953 | 0.0719 | 27.234 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2969 | 0.8607 | 1.7474 | 0.017 | 0.0135 | 37.276 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2979 | 0.5997 | 1.4244 | 0.0924 | 0.0681 | 51.308 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4484 | 0.6835 | 2.2875 | 0.5077 | 0.3433 | 65.184 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.416 | 0.5995 | 2.7997 | 0.9985 | 0.6772 | 70.041 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9142 | 1.164 | 3.6223 | 3.5439 | 2.7124 | 71.598 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3477 | 1.7672 | 18.21 | 0.0333 | 0.0239 | 18.256 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1969 | 1.5547 | 8.5384 | 0.0268 | 0.0212 | 18.188 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7937 | 1.0265 | 5.5704 | 0.0033 | 0.0024 | 18.619 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6263 | 0.7972 | 3.833 | 0.0155 | 0.0098 | 18.616 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3091 | 0.422 | 2.1919 | 0.0147 | 0.0113 | 18.583 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1632 | 0.2508 | 1.7332 | 0.0183 | 0.0137 | 18.668 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0861 | 0.1761 | 2.2237 | 0.0721 | 0.0521 | 18.615 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4137 | 0.9289 | 2.3834 | 4.2594 | 3.1183 | 63.151 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2967 | 0.7229 | 2.2155 | 3.8308 | 2.8448 | 64.853 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2405 | 0.5045 | 2.0441 | 0.2419 | 0.1897 | 64.277 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4227 | 0.6061 | 1.7198 | 2.9101 | 2.0605 | 65.362 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2153 | 0.422 | 1.5898 | 0.5649 | 0.4062 | 64.961 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.455 | 1.4054 | 2.3086 | 1.5325 | 1.0789 | 98.342 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2508 | 1.0855 | 1.3113 | 2.7242 | 1.9374 | 101.26 |
