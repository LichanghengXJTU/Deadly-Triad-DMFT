# V0252 macro and micro comparison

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
| All conditions | 104 | 0.23765 (102) | 0.4004 (102) | 5.3763 (102) | 0.011 (102) | 0.00835 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.302 (16) | 0.56815 (16) | 4.4683 (16) | 0.03495 (16) | 0.01525 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.39605 (20) | 0.6615 (20) | 4.4013 (20) | 0.0329 (20) | 0.02555 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.2688 (12) | 0.49315 (12) | 4.4164 (12) | 0.0376 (12) | 0.0259 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.15585 (14) | 0.2835 (14) | 6.012 (14) | 0.00385 (14) | 0.0031 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.1767 (14) | 0.2696 (14) | 5.4578 (14) | 0.0033 (14) | 0.0028 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.22055 (12) | 0.3531 (12) | 6.1695 (12) | 0.0051 (12) | 0.0041 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.27175 (14) | 0.5249 (14) | 5.3387 (14) | 0.0205 (14) | 0.0143 (14) |

## Paired measurements by condition

[Atlas](V0252_all_conditions_atlas.png) · [All observables and event times](V0252_grid_all_conditions_metrics.csv) · [Contrast panels](V0252_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1805 | 0.2561 | 6.1655 | 0.004 | 0.0033 | 43.986 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2151 | 0.3235 | 6.5368 | 0.0041 | 0.0027 | 44.117 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1762 | 0.2638 | 3.712 | 0.0035 | 0.0021 | 44.027 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1367 | 0.223 | 2.1167 | 0.0088 | 0.0051 | 42.468 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2377 | 0.4757 | 3.0192 | 0.0113 | 0.0091 | 34.949 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2593 | 0.4051 | 3.3858 | 0.0073 | 0.005 | 34.86 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2384 | 0.3746 | 5.0592 | 0.0148 | 0.0089 | 43.339 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2451 | 0.5135 | 5.0511 | 0.0552 | 0.0135 | 41.296 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6097 | 1.072 | 3.3734 | 0.162 | 0.1341 | 65.007 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3447 | 0.6353 | 3.8854 | 0.1284 | 0.0854 | 65.024 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4325 | 0.6228 | 8.0807 | 0.039 | 0.0335 | 61.265 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.903 | 1.1564 | 5.2768 | 0.4363 | 0.2944 | 56.774 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4594 | 0.7553 | 2.5064 | 0.0619 | 0.0335 | 64.8 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4002 | 0.8782 | 3.8588 | 0.0309 | 0.017 | 65.073 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3572 | 1.2478 | 6.2151 | 0.0626 | 0.0733 | 60.56 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5204 | 1.4444 | 5.4358 | 0.0962 | 0.0406 | 58.071 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2184 | 0.231 | 5.6599 | 0.0055 | 0.0047 | 77.519 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.304 | 0.3575 | 3.3829 | 0.0093 | 0.0078 | 83.652 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3883 | 0.5807 | 4.4603 | 0.0289 | 0.0146 | 128.37 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4244 | 0.6005 | 4.3422 | 0.0543 | 0.0543 | 122.59 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.212 | 0.2314 | 5.3806 | 0.0084 | 0.007 | 73.794 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3571 | 0.4645 | 2.0647 | 0.0321 | 0.0283 | 91.588 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4302 | 0.8482 | 1.8525 | 0.0407 | 0.0347 | 101.17 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4729 | 0.7225 | 2.9608 | 0.0234 | 0.0177 | 97.206 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1469 | 0.2535 | 6.3578 | 0.0025 | 0.0013 | 32.96 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2283 | 0.4261 | 4.2698 | 0.0421 | 0.0282 | 32.568 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4845 | 1.0396 | 6.3597 | 0.1291 | 0.0709 | 66.878 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5652 | 1.2911 | 4.3057 | 0.0844 | 0.0666 | 65.63 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1478 | 0.2585 | 4.9882 | 0.0042 | 0.0026 | 33.087 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3793 | 0.9387 | 3.6771 | 0.0252 | 0.0204 | 45.724 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.8043 | 2.6527 | 4.0263 | 0.0696 | 0.0424 | 63.351 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4038 | 1.7647 | 3.1591 | 0.0325 | 0.0155 | 62.244 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.1756 | 0.4441 | 6.3904 | 0.0333 | 0.0229 | 55.624 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.4825 | 0.8727 | 33.052 | 2.0018 | 1.0386 | 83.252 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 174 | 1 | 4 | micro half split | 0.5326 | 3.5585 | 6.8282 | 2.0397 | 0.9687 | 82.664 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 890 | 4 | 18 | micro half split | 1.1335 | 2.2509 | 26.287 | 3.8946 | 3.7531 | 49.654 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2862 | 0.4837 | 4.6657 | 0.0161 | 0.009 | 31.613 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2284 | 0.3883 | 3.8108 | 0.033 | 0.021 | 31.495 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3275 | 0.5465 | 6.0607 | 0.0324 | 0.0175 | 37.269 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2981 | 0.655 | 6.2496 | 0.121 | 0.0512 | 36.137 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2655 | 0.4413 | 5.1081 | 0.0196 | 0.0055 | 31.77 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2252 | 0.3625 | 4.1671 | 0.0105 | 0.0098 | 31.706 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2655 | 0.4757 | 5.9126 | 0.061 | 0.0298 | 38.628 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2922 | 0.6557 | 6.8536 | 0.0921 | 0.0376 | 37.287 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2721 | 0.5587 | 2.8355 | 0.0422 | 0.03 | 46.262 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2615 | 0.5452 | 3.6321 | 0.0312 | 0.022 | 46.616 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2907 | 0.5026 | 3.4323 | 0.144 | 0.085 | 56.33 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1382 | 0.2555 | 2.8777 | 0.1226 | 0.0634 | 53.114 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1703 | 0.286 | 7.8263 | 0.002 | 0.0011 | 33.06 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.178 | 0.3106 | 7.0641 | 0.0037 | 0.0026 | 33.069 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1684 | 0.3002 | 6.4918 | 0.002 | 0.0009 | 33.216 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1526 | 0.2528 | 6.1885 | 0.0072 | 0.0053 | 33.181 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1559 | 0.2813 | 5.8355 | 0.0057 | 0.0041 | 33.02 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1453 | 0.2497 | 5.6216 | 0.0085 | 0.0065 | 33.085 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1495 | 0.2419 | 5.3354 | 0.0078 | 0.0064 | 33.092 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1759 | 0.2857 | 5.0212 | 0.0048 | 0.004 | 33.111 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1831 | 0.3988 | 10.206 | 0.004 | 0.0042 | 58.157 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1558 | 0.3326 | 9.0144 | 0.0044 | 0.0036 | 47.894 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.156 | 0.3135 | 6.8825 | 0.0027 | 0.0019 | 38.143 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1424 | 0.2428 | 5.0986 | 0.0022 | 0.0014 | 31.042 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1459 | 0.2265 | 4.4965 | 0.0025 | 0.0017 | 21.74 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.1183 | 0.1792 | 4.2378 | 0.0015 | 0.0006 | 18.876 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.2461 | 0.2461 | 5.4648 | 0.0031 | 0.0028 | 86.593 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.2086 | 0.2466 | 5.6209 | 0.002 | 0.0009 | 65.597 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1904 | 0.2814 | 5.4542 | 0.0067 | 0.0052 | 43.892 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1491 | 0.2731 | 5.5475 | 0.0036 | 0.0023 | 28.489 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1526 | 0.3212 | 5.3404 | 0.0054 | 0.0041 | 21.132 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1332 | 0.2971 | 5.4144 | 0.0033 | 0.0026 | 17.779 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1232 | 0.2787 | 5.5414 | 0.0027 | 0.0023 | 18.227 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2047 | 0.2857 | 5.1435 | 0.0053 | 0.0022 | 54.929 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1777 | 0.2375 | 5.1651 | 0.0106 | 0.0075 | 49.444 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1799 | 0.2661 | 5.3719 | 0.0022 | 0.0012 | 45.785 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.162 | 0.2348 | 5.3601 | 0.0033 | 0.0032 | 42.681 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2376 | 0.3752 | 5.4614 | 0.0028 | 0.0028 | 40.867 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.168 | 0.2572 | 5.6275 | 0.0029 | 0.0035 | 38.646 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1757 | 0.2651 | 16.658 | 0.0413 | 0.0347 | 36.74 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1561 | 0.2289 | 6.6039 | 0.0004 | 0.0003 | 41.499 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.156 | 0.2297 | 6.3222 | 0.0027 | 0.0022 | 41.627 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1911 | 0.2794 | 5.8564 | 0.0027 | 0.0019 | 42.16 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1753 | 0.264 | 5.5558 | 0.0063 | 0.0047 | 43.989 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2209 | 0.3321 | 6.0169 | 0.0039 | 0.0027 | 49.624 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.239 | 0.3375 | 7.9369 | 0.008 | 0.0065 | 67.862 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3997 | 0.592 | 9.5802 | 0.0092 | 0.0064 | 97.13 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1607 | 0.3687 | 2.2571 | 0.002 | 0.0017 | 27.21 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2202 | 0.3784 | 2.541 | 0.0034 | 0.0035 | 27.934 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3118 | 0.5217 | 4.4876 | 0.0107 | 0.0056 | 39.17 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4521 | 0.5954 | 12.114 | 0.2906 | 0.1176 | 71.29 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9484 | 1.0419 | 17.928 | 1.1681 | 0.557 | 102.3 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5669 | 1.7596 | 20.662 | 0.034 | 0.0249 | 44.314 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3726 | 1.5343 | 9.8329 | 0.0312 | 0.0246 | 43.464 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9057 | 1.0162 | 6.4694 | 0.0176 | 0.0138 | 44.169 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7216 | 0.8038 | 3.9773 | 0.0183 | 0.0148 | 44.054 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3564 | 0.402 | 2.1879 | 0.0058 | 0.0045 | 43.933 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1836 | 0.2044 | 2.0338 | 0.0031 | 0.0022 | 44.024 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1107 | 0.1322 | 1.7157 | 0.0068 | 0.0054 | 43.906 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2222 | 0.5165 | 4.4511 | 0.0183 | 0.0099 | 34.482 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2584 | 0.4749 | 5.8297 | 0.0161 | 0.0123 | 36.092 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2082 | 0.4258 | 4.5683 | 0.0269 | 0.0155 | 35.677 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2505 | 0.4386 | 5.5585 | 0.0596 | 0.0355 | 35.517 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2485 | 0.5333 | 5.1189 | 0.0227 | 0.0128 | 35.165 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.6 | 1.0597 | 8.8971 | 0.2547 | 0.1907 | 60.686 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2851 | 0.6816 | 8.3536 | 0.1033 | 0.0683 | 61.83 |
