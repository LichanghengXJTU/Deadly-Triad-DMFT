# V0243 macro and micro comparison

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
| All conditions | 104 | 0.30305 (100) | 0.6903 (100) | 4.8043 (100) | 0.0021 (100) | 0.00135 (100) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.29365 (16) | 0.62695 (16) | 2.545 (16) | 0.00895 (16) | 0.00675 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.35675 (20) | 0.9373 (20) | 5.0189 (20) | 0.00085 (20) | 0.00075 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.2789 (12) | 1.359 (12) | 2.4398 (12) | 0.00165 (12) | 0 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.26635 (14) | 0.7369 (14) | 6.1579 (14) | 0.0008 (14) | 0.00015 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.27925 (12) | 0.65145 (12) | 7.0781 (12) | 0.001 (12) | 0.0003 (12) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.22615 (12) | 0.3471 (12) | 6.9008 (12) | 0.00225 (12) | 0.0014 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.43985 (14) | 1.4317 (14) | 3.2585 (14) | 0.00405 (14) | 0.0028 (14) |

## Paired measurements by condition

[Atlas](V0243_all_conditions_atlas.png) · [All observables and event times](V0243_grid_all_conditions_metrics.csv) · [Contrast panels](V0243_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2077 | 0.2985 | 7.5841 | 0.005 | 0.0041 | 41.882 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2248 | 0.3336 | 7.6698 | 0.0018 | 0.001 | 42.039 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1772 | 0.2608 | 4.1143 | 0.0016 | 0.0008 | 41.98 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1796 | 0.3023 | 2.7118 | 0.0074 | 0.0056 | 40.327 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2857 | 0.6052 | 2.0365 | 0.0084 | 0.0061 | 40.269 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3014 | 0.5775 | 2.6129 | 0.003 | 0.0019 | 40.021 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2758 | 0.3839 | 2.7459 | 0.0058 | 0.0057 | 49.799 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2267 | 0.4997 | 3.2693 | 0.0087 | 0.0074 | 46.736 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3751 | 0.8838 | 2.2683 | 0.0263 | 0.025 | 62.118 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3174 | 0.6487 | 2.1641 | 0.0279 | 0.0262 | 62.147 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3046 | 0.6719 | 1.4531 | 0.0199 | 0.0168 | 59.248 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5352 | 0.7018 | 1.9575 | 0.0379 | 0.0309 | 54.353 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.424 | 0.6788 | 1.9496 | 0.0187 | 0.0147 | 61.276 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2859 | 0.7982 | 2.4771 | 0.0312 | 0.0254 | 61.524 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4023 | 1.2169 | 1.8252 | 0.0092 | 0.0046 | 58.39 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3568 | 1.1375 | 2.6982 | 0.0413 | 0.0319 | 55.192 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2431 | 0.2576 | 7.5975 | 0.0035 | 0.003 | 74.432 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3759 | 0.4372 | 2.1921 | 0.0031 | 0.0024 | 110.8 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4527 | 0.7277 | 2.8701 | 0.005 | 0.0045 | 110.64 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.5202 | 0.7115 | 2.0593 | 0.0226 | 0.0206 | 111.26 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2745 | 0.3013 | 7.016 | 0.0007 | 0.0006 | 71.071 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.334 | 0.4087 | 2.1429 | 0.0007 | 0.0006 | 98.483 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.5464 | 0.9984 | 2.0836 | 0.0018 | 0.0014 | 89.656 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3322 | 0.5508 | 1.5045 | 0.001 | 0.0009 | 90.633 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1682 | 0.2771 | 7.6669 | 0.0025 | 0.0016 | 31.081 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2908 | 0.6232 | 2.5882 | 0.0182 | 0.0146 | 31.068 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5041 | 1.0587 | 2.5681 | 0.0523 | 0.0493 | 63.082 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.62 | 1.5053 | 2.5072 | 0.0463 | 0.0441 | 61.521 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3223 | 0.8762 | 5.9653 | 0 | 0 | 30.664 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.5851 | 3.2646 | 5.0975 | 0 | 0 | 27.173 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.7529 | 12.343 | 12.747 | 0.0002 | 0 | 19.184 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.4114 | 6.5657 | 5.9196 | 0.0003 | 0 | 19.406 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.4526 | 1.6214 | 4.9402 | 0 | 0 | 45.161 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.2797 | 2.1495 | 5.9734 | 0.0001 | 0 | 30.646 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.1619 | 3.3426 | 5.7166 | 0.0004 | 0 | 21.917 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.3376 | 6.8109 | 9.3145 | 0.0001 | 0 | 22.188 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2302 | 0.4665 | 2.7828 | 0.002 | 0.0013 | 30.779 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2406 | 0.5662 | 2.6313 | 0.0054 | 0.0051 | 30.69 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3625 | 0.6002 | 2.4049 | 0.0088 | 0.0065 | 35.988 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2248 | 0.4706 | 1.1771 | 0.0174 | 0.0152 | 33.567 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1949 | 1.0621 | 3.2053 | 0.0017 | 0 | 27.865 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2265 | 1.2438 | 1.7303 | 0.0005 | 0 | 27.602 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3483 | 1.8351 | 4.0099 | 0.0016 | 0 | 33.885 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2764 | 1.4742 | 2.4593 | 0.0024 | 0 | 32.474 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2814 | 1.5429 | 2.4382 | 0.0002 | 0 | 27.526 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.4262 | 2.2927 | 2.1588 | 0.0001 | 0 | 27.673 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3695 | 1.946 | 2.4413 | 0 | 0 | 34.051 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2821 | 1.5407 | 1.8923 | 0.0001 | 0 | 31.996 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2051 | 0.3508 | 9.1282 | 0.0023 | 0.0014 | 31.967 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1781 | 0.2996 | 8.1877 | 0.0034 | 0.0025 | 31.494 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2061 | 0.379 | 7.7147 | 0.0022 | 0.0014 | 31.268 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1611 | 0.2728 | 7.5271 | 0.0069 | 0.0052 | 31.161 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1644 | 0.2811 | 7.247 | 0.0048 | 0.0035 | 30.875 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3344 | 0.9083 | 5.2571 | 0.001 | 0 | 30.793 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3181 | 0.866 | 5.1994 | 0.0003 | 0 | 30.657 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3015 | 0.818 | 5.9108 | 0.0001 | 0 | 30.615 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.7378 | 2.0815 | 5.9515 | 0.0003 | 0.0001 | 50.855 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.4798 | 1.3699 | 6.3643 | 0.0006 | 0.0003 | 43.203 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 55 | 1 | 2 | theoretical horizon | 0.4086 | 1.1658 | 5.6096 | 0.0002 | 0.0001 | 35.434 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.3469 | 0.9838 | 5.8272 | 0.0003 | 0.0002 | 29.272 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.2312 | 0.6558 | 5.749 | 0.0004 | 0 | 20.924 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 50 | 1 | 1 | theoretical horizon | 0.1937 | 0.5492 | 8.6265 | 0.0017 | 0 | 16.025 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.2706 | 0.2706 | 7.239 | 0.001 | 0.0008 | 82.41 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.2376 | 0.2792 | 7.3887 | 0.0033 | 0.0026 | 62.209 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.209 | 0.3081 | 7.394 | 0.0027 | 0.0021 | 41.379 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 40 | 1 | 1 | theoretical horizon | 0.3177 | 1.0058 | 7.018 | 0.0013 | 0 | 26.506 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 20 | 1 | 1 | theoretical horizon | 0.3435 | 1.5166 | 5.7848 | 0.0005 | 0 | 19.335 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 10 | 1 | 1 | theoretical horizon | 0.2249 | 1.374 | 8.0393 | 0.0004 | 0 | 14.721 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.5466 | 0.9619 | 6.4305 | 0.0001 | 0 | 49.986 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 30 | 1 | 1 | theoretical horizon | 0.461 | 0.8392 | 6.1319 | 0.001 | 0 | 46.256 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1992 | 0.2975 | 6.9814 | 0.0025 | 0.0018 | 43.627 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1838 | 0.2677 | 7.2474 | 0.0016 | 0.0015 | 41.14 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2879 | 0.4637 | 7.1383 | 0.0007 | 0.0006 | 39.641 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.4402 | 0.9499 | 5.539 | 0.0001 | 0 | 37.771 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2009 | 0.3046 | 7.808 | 0.0001 | 0.0001 | 41.284 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1774 | 0.2644 | 7.9658 | 0.0007 | 0.0006 | 41.349 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2259 | 0.3118 | 7.5385 | 0.0009 | 0.0006 | 41.263 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1974 | 0.3001 | 7.3669 | 0.0019 | 0.0013 | 41.569 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2351 | 0.3493 | 6.8262 | 0.0026 | 0.0015 | 42.017 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2264 | 0.3449 | 6.9753 | 0.0041 | 0.0026 | 43.994 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2108 | 0.3104 | 7.3071 | 0.0132 | 0.0108 | 48.596 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2071 | 0.4172 | 2.4655 | 0.0004 | 0.0003 | 29.868 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3431 | 0.543 | 2.2104 | 0.0009 | 0.0009 | 30.12 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3624 | 0.5219 | 1.9839 | 0.0026 | 0.0019 | 42.544 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3131 | 0.4228 | 3.1761 | 0.0052 | 0.0035 | 76.161 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.515 | 0.6469 | 2.9403 | 0.0281 | 0.0238 | 107.78 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5179 | 1.7074 | 23.936 | 0.0091 | 0.0065 | 42.257 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3654 | 1.5287 | 11.046 | 0.0204 | 0.0158 | 41.431 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8968 | 1.0117 | 7.2808 | 0.0123 | 0.0097 | 42.167 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7185 | 0.8015 | 4.6684 | 0.0123 | 0.0096 | 41.934 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.35 | 0.3934 | 2.7062 | 0.0032 | 0.0024 | 41.847 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1947 | 0.2289 | 2.4044 | 0.0029 | 0.002 | 41.95 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1068 | 0.1291 | 2.0137 | 0.0134 | 0.0104 | 41.873 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1806 | 0.8371 | 1.9507 | 0.0004 | 0.0004 | 32.359 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.5525 | 2.5004 | 3.6061 | 0.0007 | 0.0009 | 33.32 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.5338 | 2.4111 | 2.9109 | 0.0024 | 0.0012 | 33.13 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.2946 | 1.3347 | 2.6788 | 0.001 | 0.0009 | 33.161 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.4423 | 2.0659 | 2.6541 | 0.0005 | 0.0005 | 32.652 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.4374 | 4.4743 | 5.4774 | 0.0049 | 0.0037 | 28.316 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.3831 | 3.8533 | 3.8191 | 0.0094 | 0.0032 | 29.058 |
