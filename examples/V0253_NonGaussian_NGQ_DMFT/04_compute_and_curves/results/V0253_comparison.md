# V0253 macro and micro comparison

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
| All conditions | 104 | 0.3357 (100) | 0.71205 (100) | 4.3568 (100) | 0.00235 (100) | 0.0014 (100) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.3141 (16) | 0.61065 (16) | 2.5003 (16) | 0.0081 (16) | 0.0054 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.51915 (20) | 0.931 (20) | 5.3145 (20) | 0.00085 (20) | 0.00075 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.36165 (12) | 1.5131 (12) | 2.6428 (12) | 0.00165 (12) | 0 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.2703 (14) | 0.7467 (14) | 6.1709 (14) | 0.0008 (14) | 0.00015 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.2819 (12) | 0.65145 (12) | 7.0047 (12) | 0.001 (12) | 0.00035 (12) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.2272 (12) | 0.34695 (12) | 6.8481 (12) | 0.0022 (12) | 0.00135 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.4225 (14) | 1.4556 (14) | 3.4105 (14) | 0.00415 (14) | 0.0028 (14) |

## Paired measurements by condition

[Atlas](V0253_all_conditions_atlas.png) · [All observables and event times](V0253_grid_all_conditions_metrics.csv) · [Contrast panels](V0253_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2074 | 0.2973 | 7.5738 | 0.0049 | 0.0041 | 42.077 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2234 | 0.3309 | 7.6481 | 0.0018 | 0.001 | 42.23 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1775 | 0.2609 | 4.0754 | 0.0015 | 0.0007 | 42.203 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1853 | 0.3133 | 2.7311 | 0.0072 | 0.0054 | 40.623 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3009 | 0.6511 | 2.5912 | 0.0074 | 0.0053 | 33.997 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2659 | 0.4145 | 2.666 | 0.0038 | 0.0027 | 33.898 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.299 | 0.4458 | 2.9185 | 0.0046 | 0.0047 | 42.51 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2471 | 0.5674 | 3.2871 | 0.0069 | 0.0054 | 40.531 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4042 | 0.8044 | 1.8833 | 0.027 | 0.0255 | 62.14 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3273 | 0.5702 | 1.8682 | 0.028 | 0.0264 | 62.068 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3422 | 0.692 | 1.5635 | 0.0202 | 0.0168 | 59.205 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5223 | 0.7168 | 1.8449 | 0.0366 | 0.0302 | 54.182 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4388 | 0.6814 | 1.7775 | 0.0186 | 0.0146 | 62.031 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3396 | 0.9152 | 2.3849 | 0.0314 | 0.0255 | 62.323 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4231 | 1.2582 | 1.9494 | 0.0088 | 0.0042 | 58.653 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3596 | 1.0356 | 2.4094 | 0.0403 | 0.0313 | 55.98 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2439 | 0.2583 | 7.5771 | 0.0035 | 0.003 | 74.457 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3722 | 0.4655 | 2.1298 | 0.0029 | 0.0024 | 80.89 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.5103 | 0.7925 | 3.1486 | 0.0049 | 0.0043 | 125.15 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.528 | 0.7142 | 2.1477 | 0.0226 | 0.0205 | 119.48 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2739 | 0.3006 | 7.0129 | 0.0007 | 0.0006 | 71.092 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3343 | 0.4173 | 2.2245 | 0.0007 | 0.0006 | 89.138 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.5607 | 0.9821 | 2.0147 | 0.0018 | 0.0014 | 98.853 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3373 | 0.5523 | 1.4896 | 0.001 | 0.0009 | 94.962 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1686 | 0.278 | 7.6316 | 0.0025 | 0.0016 | 31.397 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2581 | 0.5711 | 3.1379 | 0.0148 | 0.0127 | 30.715 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.566 | 1.0345 | 3.1595 | 0.0533 | 0.0501 | 63.399 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5982 | 1.4311 | 2.6952 | 0.0471 | 0.0448 | 62.524 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.324 | 0.8799 | 5.9229 | 0 | 0 | 30.998 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 1.2699 | 4.9465 | 7.4236 | 0 | 0 | 44.068 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 1.545 | 12.742 | 13.766 | 0.0002 | 0 | 38.483 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.5774 | 7.2063 | 7.1182 | 0.0003 | 0 | 25.228 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.4633 | 1.6321 | 4.7061 | 0 | 0 | 47.154 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.6504 | 2.5358 | 6.51 | 0.0001 | 0 | 69.413 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.6215 | 4.1542 | 7.6945 | 0.0004 | 0 | 69.674 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.5287 | 6.7479 | 9.6723 | 0.0001 | 0 | 35.457 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2519 | 0.4683 | 2.9298 | 0.0025 | 0.0028 | 29.765 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2668 | 0.5134 | 2.6425 | 0.004 | 0.0034 | 29.891 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3862 | 0.7099 | 3.5691 | 0.0108 | 0.008 | 36.468 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.273 | 0.5889 | 1.5163 | 0.015 | 0.0135 | 35.375 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.232 | 1.1562 | 2.5831 | 0.0017 | 0 | 30.703 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2878 | 1.4274 | 2.4798 | 0.0005 | 0 | 30.601 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3371 | 1.5988 | 3.0347 | 0.0016 | 0 | 37.759 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.4021 | 1.9217 | 2.6431 | 0.0024 | 0 | 36.463 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.6659 | 2.5446 | 3.1964 | 0.0002 | 0 | 44.62 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.6189 | 2.2995 | 2.2345 | 0.0001 | 0 | 44.979 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.6137 | 2.1845 | 2.4274 | 0 | 0 | 55.025 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.5375 | 2.0128 | 2.9762 | 0.0001 | 0 | 51.815 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2065 | 0.3547 | 9.1303 | 0.0024 | 0.0015 | 32.275 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.181 | 0.3064 | 8.1942 | 0.0034 | 0.0025 | 31.821 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2078 | 0.3825 | 7.7155 | 0.0023 | 0.0015 | 31.62 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1623 | 0.2764 | 7.4841 | 0.0068 | 0.0051 | 31.499 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1649 | 0.2815 | 7.1971 | 0.0048 | 0.0035 | 31.216 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3288 | 0.8917 | 5.0336 | 0.001 | 0 | 31.135 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3161 | 0.859 | 4.916 | 0.0003 | 0 | 30.997 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.3072 | 0.832 | 5.7003 | 0.0001 | 0 | 30.968 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.7543 | 2.1185 | 5.8746 | 0.0003 | 0.0001 | 51.573 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.4927 | 1.402 | 6.4672 | 0.0006 | 0.0003 | 43.667 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 55 | 1 | 2 | theoretical horizon | 0.4161 | 1.1854 | 5.627 | 0.0002 | 0.0001 | 35.743 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.3373 | 0.9557 | 5.7334 | 0.0003 | 0.0002 | 29.48 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.2334 | 0.6614 | 5.571 | 0.0004 | 0 | 21.069 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 50 | 1 | 1 | theoretical horizon | 0.1939 | 0.5498 | 8.4604 | 0.0017 | 0 | 16.121 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.2707 | 0.2707 | 7.2049 | 0.001 | 0.0008 | 82.41 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.2379 | 0.2796 | 7.3561 | 0.0033 | 0.0026 | 62.285 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2088 | 0.3072 | 7.3255 | 0.0027 | 0.0021 | 41.591 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 40 | 1 | 1 | theoretical horizon | 0.3455 | 1.0908 | 6.8376 | 0.0013 | 0 | 26.92 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 20 | 1 | 1 | theoretical horizon | 0.3554 | 1.5644 | 5.465 | 0.0005 | 0 | 19.923 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 10 | 1 | 1 | theoretical horizon | 0.2279 | 1.3756 | 7.0564 | 0.0004 | 0 | 15.619 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.5492 | 0.9663 | 6.4201 | 0.0001 | 0 | 50.094 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 30 | 1 | 1 | theoretical horizon | 0.4558 | 0.8295 | 6.0002 | 0.001 | 0 | 46.368 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2026 | 0.3039 | 6.9531 | 0.0024 | 0.0018 | 43.755 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1826 | 0.2654 | 7.1997 | 0.0016 | 0.0015 | 41.264 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2931 | 0.4734 | 7.153 | 0.0007 | 0.0007 | 39.801 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.4456 | 0.9614 | 5.6092 | 0.0001 | 0 | 37.894 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1988 | 0.3001 | 7.7826 | 0.0001 | 0.0001 | 41.495 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1772 | 0.2638 | 7.927 | 0.0007 | 0.0006 | 41.545 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.226 | 0.3125 | 7.5131 | 0.0008 | 0.0006 | 41.453 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1974 | 0.3001 | 7.3412 | 0.0019 | 0.0013 | 41.759 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2332 | 0.3454 | 6.7851 | 0.0025 | 0.0014 | 42.252 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2284 | 0.3485 | 6.9111 | 0.0041 | 0.0026 | 44.177 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.211 | 0.3111 | 7.2688 | 0.0132 | 0.0108 | 48.793 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1833 | 0.4819 | 2.7308 | 0.0004 | 0.0003 | 25.984 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2772 | 0.456 | 2.5225 | 0.0009 | 0.0009 | 26.608 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3629 | 0.524 | 2.3242 | 0.003 | 0.0023 | 38.022 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3421 | 0.4505 | 2.8709 | 0.0057 | 0.0037 | 69.247 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5182 | 0.6494 | 3.3897 | 0.0291 | 0.0244 | 99.448 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5192 | 1.7093 | 23.698 | 0.0092 | 0.0066 | 42.416 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3652 | 1.5286 | 10.951 | 0.0204 | 0.0158 | 41.595 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8965 | 1.011 | 7.2446 | 0.0123 | 0.0097 | 42.348 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7183 | 0.8013 | 4.5946 | 0.0124 | 0.0096 | 42.173 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3497 | 0.3929 | 2.6889 | 0.0033 | 0.0024 | 42.043 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1938 | 0.2273 | 2.3817 | 0.0028 | 0.002 | 42.156 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1068 | 0.1293 | 2.0097 | 0.0134 | 0.0104 | 42.038 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.3097 | 1.3826 | 3.3824 | 0.0004 | 0.0004 | 33.231 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.4682 | 2.0235 | 2.4794 | 0.0007 | 0.0009 | 34.901 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.3768 | 1.6408 | 2.6112 | 0.0024 | 0.0012 | 34.421 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.2443 | 1.062 | 4.1191 | 0.0009 | 0.0009 | 34.278 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.3736 | 1.661 | 2.1371 | 0.0005 | 0.0005 | 33.959 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.6476 | 3.6682 | 3.8623 | 0.005 | 0.0037 | 51.015 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.6567 | 3.6385 | 3.4386 | 0.0095 | 0.0032 | 53.038 |
