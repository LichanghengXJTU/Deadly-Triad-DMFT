# V0219 macro and micro comparison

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
| All conditions | 104 | 0.2612 (101) | 0.551 (101) | 3.312 (101) | 0.0863 (101) | 0.0524 (101) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.3445 (16) | 0.89125 (16) | 2.272 (16) | 0.15255 (16) | 0.1071 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.32075 (20) | 1.216 (20) | 3.2435 (20) | 0.10995 (20) | 0.0719 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.39275 (12) | 0.7817 (12) | 2.0966 (12) | 0.5759 (12) | 0.3743 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.123 (14) | 0.27865 (14) | 5.8583 (14) | 0.0185 (14) | 0.0126 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.12 (13) | 0.3075 (13) | 5.395 (13) | 0.0341 (13) | 0.0253 (13) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.1667 (12) | 0.4136 (12) | 5.4771 (12) | 0.0748 (12) | 0.0457 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.38 (14) | 0.777 (14) | 2.1852 (14) | 0.15665 (14) | 0.121 (14) |

## Paired measurements by condition

[Atlas](V0219_all_conditions_atlas.png) · [All observables and event times](V0219_grid_all_conditions_metrics.csv) · [Contrast panels](V0219_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1176 | 0.2609 | 6.2517 | 0.0522 | 0.038 | 18.458 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1129 | 0.2756 | 6.1023 | 0.046 | 0.0334 | 18.542 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.089 | 0.2381 | 3.4693 | 0.023 | 0.0185 | 17.645 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0653 | 0.1897 | 2.6247 | 0.0288 | 0.0181 | 14.046 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3009 | 0.5288 | 1.8728 | 0.2858 | 0.223 | 62.529 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5526 | 0.9146 | 3.1517 | 0.191 | 0.1378 | 63.102 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4455 | 0.8679 | 1.8852 | 0.56 | 0.4036 | 78.869 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6157 | 0.8484 | 2.0149 | 0.9525 | 0.6777 | 82.899 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.281 | 0.8449 | 1.4627 | 0.2365 | 0.1536 | 79.72 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5688 | 1.771 | 2.1499 | 0.1595 | 0.1059 | 80.122 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3568 | 1.0254 | 1.6239 | 0.2955 | 0.236 | 86.511 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4944 | 1.2703 | 2.6498 | 1.1853 | 0.8568 | 77.888 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3322 | 0.9761 | 2.394 | 0.0948 | 0.0565 | 77.563 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5225 | 1.2942 | 2.138 | 0.1456 | 0.1083 | 77.869 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5956 | 2.0292 | 3.312 | 0.1128 | 0.0685 | 83.678 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3103 | 1.1324 | 1.7974 | 0.1429 | 0.0749 | 77.066 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1233 | 0.3096 | 5.4898 | 0.0382 | 0.0302 | 18.284 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2833 | 0.5694 | 1.5095 | 0.0916 | 0.0633 | 64.891 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2612 | 0.8768 | 4.0848 | 0.0621 | 0.05 | 88.484 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.5026 | 1.462 | 3.2363 | 0.0117 | 0.0045 | 88.594 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1166 | 0.3266 | 4.8535 | 0.0209 | 0.0161 | 17.854 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3206 | 0.551 | 2.0207 | 0.1969 | 0.1528 | 62.983 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.1803 | 2.528 | 2.6092 | 0.0585 | 0.0402 | 89.004 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.7315 | 2.5135 | 2.1272 | 0.0289 | 0.0217 | 87.796 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.12 | 0.2773 | 6.2144 | 0.0083 | 0.0047 | 18.778 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6001 | 0.9667 | 2.0832 | 0.5927 | 0.4305 | 62.97 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3434 | 0.97 | 1.8878 | 0.0735 | 0.0487 | 78.957 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4358 | 1.508 | 1.9361 | 0.2246 | 0.1527 | 77.409 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1129 | 0.2621 | 5.0413 | 0.1724 | 0.1133 | 19.189 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3209 | 0.5136 | 2.3514 | 0.1283 | 0.0805 | 67.461 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6505 | 2.2998 | 3.2508 | 0.2073 | 0.1333 | 99.229 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7322 | 1.9292 | 2.4347 | 0.0382 | 0.0171 | 95.056 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 934 | 4 | 19 | gaussian pole | 1.3471 | 1.6927 | 62.98 | 11.908 | 7.7742 | 23.431 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 143 | 1 | 3 | gaussian pole | 0.1342 | 2.5376 | 6.2678 | 6.3444 | 5.641 | 16.31 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 187 | 1 | 4 | gaussian pole | 0.0992 | 4.8941 | 6.4692 | 1.754 | 1.9883 | 12.541 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 179 | 1 | 4 | gaussian pole | 0.1107 | 5.5719 | 7.9026 | 2.6986 | 2.4306 | 12.555 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.331 | 0.5816 | 1.5686 | 0.3639 | 0.2428 | 63.708 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3263 | 0.5329 | 2.468 | 0.1286 | 0.0808 | 64.09 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4937 | 0.8282 | 1.683 | 0.5899 | 0.442 | 80.191 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3803 | 0.6892 | 1.6521 | 2.7264 | 1.9672 | 84.967 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.323 | 0.8868 | 2.4395 | 0.1018 | 0.0654 | 64.874 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4052 | 0.7846 | 2.2681 | 0.5062 | 0.3444 | 64.695 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5019 | 0.9886 | 2.1596 | 0.5619 | 0.3648 | 81.695 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6377 | 0.8643 | 2.4531 | 1.4547 | 1.0813 | 86.703 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3603 | 0.5892 | 2.0336 | 0.4866 | 0.3273 | 67.298 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5611 | 0.7788 | 1.735 | 0.5937 | 0.3838 | 67.007 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.8892 | 1.309 | 2.3916 | 0.7487 | 0.478 | 86.587 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3584 | 0.6035 | 1.7335 | 2.2824 | 1.5156 | 92.536 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1692 | 0.3371 | 7.6263 | 0.0154 | 0.0101 | 18.377 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1141 | 0.2615 | 6.7819 | 0.008 | 0.0052 | 18.604 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.114 | 0.2372 | 6.1772 | 0.0301 | 0.0218 | 18.819 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1127 | 0.2688 | 5.889 | 0.021 | 0.0139 | 18.878 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1196 | 0.278 | 5.8276 | 0.0218 | 0.0136 | 18.897 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1321 | 0.4037 | 5.7323 | 0.0153 | 0.0098 | 18.95 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1206 | 0.2715 | 5.0385 | 0.0368 | 0.0262 | 19.128 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1282 | 0.2941 | 5.0926 | 0.0089 | 0.0052 | 19.301 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1443 | 0.4519 | 11.17 | 0.3139 | 0.2372 | 19.012 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1328 | 0.4827 | 9.5445 | 0.0247 | 0.0199 | 19.13 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1254 | 0.3109 | 6.5932 | 0.016 | 0.0116 | 19.484 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1267 | 0.2793 | 5.5385 | 0.1039 | 0.075 | 18.295 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1064 | 0.2232 | 4.4872 | 0.0034 | 0.0014 | 13.134 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.071 | 0.1879 | 4.4393 | 0.0021 | 0.0007 | 9.3225 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.1296 | 0.3075 | 5.4108 | 0.0116 | 0.0066 | 18.741 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.1503 | 0.3356 | 5.3292 | 0.0085 | 0.0059 | 18.773 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1646 | 0.3367 | 5.3656 | 0.0109 | 0.0076 | 18.746 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.112 | 0.2637 | 5.395 | 0.0863 | 0.0623 | 18.794 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1594 | 0.3639 | 5.8503 | 0.0443 | 0.0297 | 18.885 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.12 | 0.2803 | 5.5057 | 0.0357 | 0.0253 | 19.035 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1184 | 0.3551 | 5.6113 | 0.0153 | 0.0121 | 19.325 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1509 | 0.3158 | 5.3258 | 0.0472 | 0.0262 | 20.628 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1295 | 0.328 | 5.3102 | 0.0606 | 0.0379 | 19.064 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1064 | 0.2278 | 5.2633 | 0.0406 | 0.0298 | 17.995 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1062 | 0.2631 | 5.1578 | 0.0341 | 0.0293 | 17.424 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1134 | 0.2594 | 5.4186 | 0.0203 | 0.0186 | 17.048 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1069 | 0.2666 | 7.6603 | 0.0059 | 0.0063 | 17.128 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | micro half split | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1141 | 0.2332 | 6.877 | 0.0005 | 0.0004 | 17.469 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1335 | 0.3176 | 6.3973 | 0.0039 | 0.003 | 17.569 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1146 | 0.3019 | 5.5341 | 0.0347 | 0.0256 | 18.013 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1212 | 0.2634 | 5.42 | 0.0043 | 0.0034 | 18.712 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1232 | 0.2736 | 5.779 | 0.0571 | 0.039 | 20.201 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1512 | 0.3985 | 7.3922 | 0.1045 | 0.0524 | 23.233 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1822 | 0.4287 | 8.4654 | 0.1948 | 0.0714 | 27.023 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2966 | 0.86 | 1.7353 | 0.017 | 0.0135 | 37.656 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.311 | 0.6153 | 1.5123 | 0.0925 | 0.0681 | 51.991 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4563 | 0.6905 | 1.8968 | 0.5138 | 0.347 | 66.173 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4636 | 0.6483 | 1.7381 | 0.9937 | 0.6731 | 71.638 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5354 | 0.7828 | 3.1238 | 3.5317 | 2.7051 | 73.503 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3473 | 1.7668 | 21.299 | 0.0333 | 0.0239 | 18.097 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1969 | 1.5546 | 9.9673 | 0.0268 | 0.0211 | 18.026 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7941 | 1.027 | 6.4633 | 0.0033 | 0.0025 | 18.46 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6263 | 0.7972 | 4.4302 | 0.0154 | 0.0098 | 18.459 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3086 | 0.4215 | 2.2147 | 0.0147 | 0.0114 | 18.43 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.163 | 0.2507 | 1.6285 | 0.0183 | 0.0137 | 18.517 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0859 | 0.1758 | 2.284 | 0.072 | 0.052 | 18.452 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.443 | 0.9601 | 2.3336 | 4.2664 | 3.1235 | 63.803 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.3286 | 0.7568 | 2.0633 | 3.8441 | 2.8545 | 65.494 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2504 | 0.5143 | 1.8782 | 0.2413 | 0.19 | 64.929 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4314 | 0.6151 | 1.6135 | 2.9243 | 2.0697 | 66.028 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1923 | 0.3983 | 1.5153 | 0.5615 | 0.404 | 65.64 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4604 | 1.4145 | 2.1558 | 1.538 | 1.0819 | 97.359 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2489 | 1.0852 | 1.351 | 2.7053 | 1.9242 | 99.983 |
