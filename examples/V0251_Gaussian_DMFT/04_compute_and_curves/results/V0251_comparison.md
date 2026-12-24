# V0251 macro and micro comparison

Gaussian DMFT integrates observables over the predicted field law. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2. Each microscopic replica uses one rollout of B transitions per update (CUDA paths = 1, horizon = B). The R replicas evolve independently. Their average estimates the observables after the update.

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
| All conditions | 104 | 0.2436 (102) | 0.41465 (102) | 5.7296 (102) | 0.015 (102) | 0.01 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.30485 (16) | 0.5375 (16) | 4.0827 (16) | 0.02605 (16) | 0.0183 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.38205 (20) | 0.6462 (20) | 5.0543 (20) | 0.0347 (20) | 0.0249 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.26635 (12) | 0.48815 (12) | 6.5529 (12) | 0.04265 (12) | 0.0273 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.15765 (14) | 0.2793 (14) | 6.1288 (14) | 0.0032 (14) | 0.00245 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.1786 (14) | 0.26745 (14) | 5.5119 (14) | 0.00385 (14) | 0.00265 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.2226 (12) | 0.36875 (12) | 6.4656 (12) | 0.0067 (12) | 0.0038 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.2734 (14) | 0.54925 (14) | 7.1529 (14) | 0.0285 (14) | 0.02055 (14) |

## Paired measurements by condition

[Atlas](V0251_all_conditions_atlas.png) · [All observables and event times](V0251_grid_all_conditions_metrics.csv) · [Contrast panels](V0251_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1804 | 0.2565 | 6.2606 | 0.004 | 0.0031 | 44.079 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2161 | 0.3263 | 6.5819 | 0.0057 | 0.0041 | 44.188 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1785 | 0.2662 | 3.7712 | 0.0043 | 0.0028 | 44.067 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1386 | 0.2252 | 2.1533 | 0.0095 | 0.0056 | 42.585 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2412 | 0.4771 | 5.485 | 0.0335 | 0.0246 | 35.567 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2836 | 0.4332 | 6.0644 | 0.0208 | 0.0104 | 35.426 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2701 | 0.4342 | 8.7526 | 0.0181 | 0.0132 | 43.807 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2587 | 0.5265 | 8.5173 | 0.0672 | 0.0437 | 41.593 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.569 | 1.0075 | 2.9561 | 0.0711 | 0.0722 | 64.457 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3261 | 0.6102 | 3.1149 | 0.0462 | 0.0406 | 64.412 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3924 | 0.5485 | 5.7507 | 0.1104 | 0.0748 | 60.821 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8171 | 1.0699 | 4.34 | 0.1585 | 0.1193 | 56.187 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3994 | 0.6388 | 1.9051 | 0.0219 | 0.0159 | 63.099 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3908 | 0.8635 | 2.598 | 0.0221 | 0.0184 | 63.39 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.345 | 1.2351 | 3.3545 | 0.0581 | 0.0489 | 59.365 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4163 | 1.3403 | 3.8255 | 0.03 | 0.0182 | 56.746 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2183 | 0.231 | 5.7086 | 0.0063 | 0.0053 | 77.761 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3412 | 0.4039 | 7.829 | 0.01 | 0.01 | 87.136 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3877 | 0.5792 | 4.3424 | 0.0321 | 0.0299 | 128.55 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4053 | 0.5785 | 3.1059 | 0.0519 | 0.0499 | 121.11 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2129 | 0.2321 | 5.4317 | 0.0084 | 0.007 | 74.018 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3764 | 0.4834 | 2.4285 | 0.0359 | 0.0314 | 92.391 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.442 | 0.8634 | 1.9059 | 0.0404 | 0.0359 | 101.48 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4728 | 0.7132 | 2.7574 | 0.0163 | 0.0122 | 96.279 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1485 | 0.2586 | 6.4715 | 0.0023 | 0.0014 | 32.978 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2733 | 0.4649 | 6.6881 | 0.0143 | 0.0081 | 34.192 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4609 | 0.9929 | 5.0356 | 0.0398 | 0.0308 | 65.207 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5478 | 1.2672 | 2.8627 | 0.0422 | 0.0413 | 63.547 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1478 | 0.2573 | 5.0731 | 0.0043 | 0.0026 | 33.084 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3749 | 0.9325 | 3.7653 | 0.0408 | 0.0172 | 44.779 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.781 | 2.6286 | 4.1148 | 0.0345 | 0.0227 | 62.686 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3966 | 1.7541 | 2.8791 | 0.0204 | 0.0191 | 60.998 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.1677 | 0.4254 | 13.186 | 0.0349 | 0.0271 | 54.222 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.487 | 0.8244 | 31.18 | 0.8914 | 1.1944 | 72.552 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.4076 | 0.9512 | 27.642 | 3.026 | 2.7371 | 71.647 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.3581 | 1.1762 | 19.965 | 2.2218 | 2.0798 | 39.641 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2881 | 0.4796 | 6.7044 | 0.0171 | 0.009 | 32.973 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2265 | 0.3821 | 6.4014 | 0.0135 | 0.01 | 32.899 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.296 | 0.5167 | 9.8107 | 0.043 | 0.0174 | 37.995 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2918 | 0.6485 | 10.171 | 0.0463 | 0.0466 | 36.024 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2677 | 0.4446 | 8.3693 | 0.0174 | 0.006 | 32.086 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.236 | 0.3661 | 5.9682 | 0.0423 | 0.0336 | 32.033 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2343 | 0.4439 | 10.12 | 0.0326 | 0.0215 | 38.494 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2744 | 0.6363 | 10.287 | 0.0571 | 0.0531 | 37.149 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.265 | 0.51 | 2.8002 | 0.0451 | 0.0311 | 45.329 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2542 | 0.536 | 3.4587 | 0.0342 | 0.0235 | 45.682 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2894 | 0.4967 | 3.2099 | 0.0882 | 0.0559 | 55.567 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1421 | 0.2592 | 2.3387 | 0.1117 | 0.0669 | 52.323 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1743 | 0.2945 | 7.8937 | 0.0023 | 0.0012 | 33.055 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1755 | 0.3061 | 7.1722 | 0.003 | 0.0019 | 33.059 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1654 | 0.2928 | 6.572 | 0.0024 | 0.0013 | 33.175 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1531 | 0.2532 | 6.2974 | 0.0079 | 0.006 | 33.17 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1556 | 0.2794 | 5.9603 | 0.0057 | 0.0042 | 33.001 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1534 | 0.267 | 5.8146 | 0.0099 | 0.0079 | 33.112 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1497 | 0.2391 | 5.4156 | 0.0077 | 0.0063 | 33.064 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1701 | 0.2792 | 5.1057 | 0.0061 | 0.0045 | 33.065 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1821 | 0.3938 | 10.094 | 0.0034 | 0.0029 | 57.839 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1598 | 0.3413 | 8.967 | 0.0029 | 0.0025 | 47.757 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1597 | 0.3241 | 6.9768 | 0.0034 | 0.0024 | 38.157 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1428 | 0.2427 | 5.1616 | 0.0015 | 0.0009 | 31.064 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1462 | 0.2266 | 4.5121 | 0.0018 | 0.0012 | 21.777 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.1192 | 0.1803 | 4.2937 | 0.002 | 0.0009 | 18.814 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.2468 | 0.2468 | 5.5356 | 0.004 | 0.0037 | 86.975 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.2088 | 0.2469 | 5.7084 | 0.0023 | 0.0012 | 65.843 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1936 | 0.2869 | 5.5662 | 0.0077 | 0.006 | 43.946 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1473 | 0.2677 | 5.6995 | 0.0042 | 0.0027 | 28.425 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1522 | 0.3194 | 5.4163 | 0.0031 | 0.002 | 20.953 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1338 | 0.298 | 5.4883 | 0.0028 | 0.0019 | 17.574 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1202 | 0.2743 | 5.6933 | 0.0053 | 0.0044 | 17.859 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2036 | 0.2835 | 5.2712 | 0.0063 | 0.0026 | 55.287 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1793 | 0.2389 | 5.3408 | 0.0099 | 0.007 | 49.695 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1806 | 0.266 | 5.4834 | 0.003 | 0.0019 | 45.881 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.163 | 0.2362 | 5.4066 | 0.0037 | 0.0035 | 42.747 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2343 | 0.3708 | 5.4546 | 0.002 | 0.0018 | 40.892 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1684 | 0.2578 | 5.8545 | 0.0026 | 0.0026 | 38.671 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1779 | 0.2672 | 19.485 | 0.0475 | 0.0401 | 36.744 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1559 | 0.2287 | 6.6052 | 0.0002 | 0.0002 | 41.499 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1556 | 0.2294 | 6.326 | 0.0028 | 0.0023 | 41.63 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1904 | 0.2782 | 5.924 | 0.0035 | 0.0027 | 42.196 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1773 | 0.2662 | 5.6267 | 0.0057 | 0.0042 | 44.065 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2163 | 0.3214 | 6.1123 | 0.0044 | 0.0029 | 49.702 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.25 | 0.3516 | 8.1659 | 0.0096 | 0.0077 | 68.661 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3524 | 0.496 | 9.0586 | 0.0077 | 0.0034 | 96.647 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1703 | 0.3859 | 2.4942 | 0.0039 | 0.0031 | 28.484 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2289 | 0.392 | 3.2429 | 0.0132 | 0.0114 | 29.269 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3146 | 0.5255 | 7.8766 | 0.0202 | 0.0122 | 39.556 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3773 | 0.5229 | 16.976 | 0.0994 | 0.0677 | 71.921 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7789 | 0.8741 | 21.237 | 0.3183 | 0.1797 | 103.12 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.557 | 1.7491 | 21.011 | 0.0276 | 0.0196 | 44.355 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3765 | 1.5384 | 9.9868 | 0.0322 | 0.0252 | 43.531 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9091 | 1.0206 | 6.5473 | 0.0209 | 0.0164 | 44.224 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7236 | 0.8063 | 3.9634 | 0.0157 | 0.0126 | 44.109 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3566 | 0.402 | 2.1364 | 0.0063 | 0.0047 | 44.006 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1839 | 0.2052 | 2.0105 | 0.0036 | 0.0024 | 44.095 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1137 | 0.1377 | 1.7617 | 0.0047 | 0.0036 | 44.027 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.254 | 0.5502 | 7.9029 | 0.0142 | 0.006 | 34.497 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2784 | 0.4954 | 8.2532 | 0.0341 | 0.0225 | 36.104 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2198 | 0.4292 | 7.3264 | 0.0294 | 0.0215 | 35.678 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.246 | 0.4369 | 8.6309 | 0.0679 | 0.0398 | 35.468 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2684 | 0.5483 | 8.1005 | 0.0514 | 0.0333 | 35.143 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.6313 | 1.0891 | 6.9794 | 0.0604 | 0.0702 | 59.962 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2585 | 0.6527 | 5.8366 | 0.1141 | 0.0661 | 61.019 |
