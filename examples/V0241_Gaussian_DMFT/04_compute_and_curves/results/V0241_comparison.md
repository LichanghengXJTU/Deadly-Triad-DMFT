# V0241 macro and micro comparison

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
| All conditions | 104 | 0.2191 (102) | 0.38295 (102) | 3.3809 (102) | 0.01555 (102) | 0.0103 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.289 (16) | 0.5316 (16) | 2.1806 (16) | 0.02745 (16) | 0.0189 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.36995 (20) | 0.5856 (20) | 2.7812 (20) | 0.03065 (20) | 0.0233 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.24795 (12) | 0.4702 (12) | 2.2795 (12) | 0.0422 (12) | 0.0272 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.15625 (14) | 0.27525 (14) | 6.1628 (14) | 0.0032 (14) | 0.00245 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.1777 (14) | 0.26225 (14) | 5.6268 (14) | 0.0038 (14) | 0.0027 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.21995 (12) | 0.3483 (12) | 5.81 (12) | 0.00675 (12) | 0.00385 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.2651 (14) | 0.58215 (14) | 2.4436 (14) | 0.0262 (14) | 0.019 (14) |

## Paired measurements by condition

[Atlas](V0241_all_conditions_atlas.png) · [All observables and event times](V0241_grid_all_conditions_metrics.csv) · [Contrast panels](V0241_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1804 | 0.2572 | 6.2491 | 0.0041 | 0.0032 | 43.894 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2175 | 0.329 | 6.5647 | 0.0058 | 0.0041 | 44.006 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1775 | 0.2651 | 3.775 | 0.0043 | 0.0027 | 43.855 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1345 | 0.2176 | 2.209 | 0.0095 | 0.0056 | 42.306 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2087 | 0.4509 | 2.326 | 0.0203 | 0.0185 | 41.584 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2835 | 0.4861 | 1.997 | 0.0176 | 0.01 | 41.306 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2015 | 0.3516 | 2.6297 | 0.0378 | 0.0162 | 50.892 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1919 | 0.3692 | 2.1522 | 0.0532 | 0.037 | 47.647 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4159 | 1.0143 | 2.5071 | 0.0622 | 0.0613 | 65.327 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2945 | 0.5771 | 1.8939 | 0.0504 | 0.0411 | 65.383 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3635 | 0.5896 | 1.3576 | 0.0908 | 0.044 | 61.388 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6035 | 0.806 | 2.1204 | 0.1459 | 0.1176 | 56.72 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3654 | 0.6384 | 1.81 | 0.0228 | 0.0162 | 62.468 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3399 | 0.7488 | 1.7822 | 0.023 | 0.0193 | 62.713 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3308 | 1.2643 | 1.733 | 0.0523 | 0.0451 | 59.174 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3397 | 1.3137 | 2.5412 | 0.0319 | 0.0205 | 55.956 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2178 | 0.2305 | 5.751 | 0.0063 | 0.0053 | 77.737 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.306 | 0.3484 | 2.2122 | 0.0115 | 0.01 | 114.4 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3593 | 0.5649 | 2.105 | 0.0303 | 0.0295 | 114.66 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4133 | 0.5915 | 1.8443 | 0.0516 | 0.0493 | 113.04 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2128 | 0.2321 | 5.509 | 0.0084 | 0.007 | 73.999 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4083 | 0.5251 | 1.9524 | 0.038 | 0.0325 | 101.27 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4269 | 0.8744 | 2.0685 | 0.0402 | 0.0358 | 92.611 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4687 | 0.7087 | 2.4792 | 0.0162 | 0.0121 | 92.025 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1479 | 0.2576 | 6.4758 | 0.0023 | 0.0014 | 32.679 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2634 | 0.5192 | 2.4504 | 0.0119 | 0.0066 | 32.812 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.424 | 1.003 | 2.7467 | 0.0436 | 0.0301 | 66.133 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5777 | 1.3656 | 1.9416 | 0.0423 | 0.0409 | 62.703 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1471 | 0.2558 | 5.2462 | 0.0042 | 0.0025 | 32.772 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.22 | 0.6191 | 2.8158 | 0.0301 | 0.0119 | 31.79 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5399 | 2.3618 | 4.04 | 0.0361 | 0.0235 | 63.014 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3806 | 1.6766 | 2.425 | 0.0204 | 0.0191 | 60.882 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.1692 | 0.431 | 9.4209 | 0.031 | 0.0231 | 52.521 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.145 | 0.5797 | 4.497 | 0.3442 | 0.2483 | 37.525 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.3863 | 1.0477 | 3.8298 | 2.6118 | 2.4368 | 40.879 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.436 | 1.3218 | 3.9016 | 2.7168 | 2.5555 | 34.607 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2495 | 0.4517 | 2.3269 | 0.0362 | 0.0193 | 32.495 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1593 | 0.3257 | 2.4303 | 0.0154 | 0.0066 | 32.418 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3089 | 0.4887 | 2.2284 | 0.0438 | 0.0227 | 37.292 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2245 | 0.5294 | 1.6457 | 0.0518 | 0.0458 | 34.928 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2879 | 0.4399 | 2.5374 | 0.0137 | 0.0084 | 32.419 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2291 | 0.3759 | 2.5288 | 0.046 | 0.0388 | 32.179 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2673 | 0.5579 | 2.2578 | 0.0232 | 0.019 | 36.997 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.32 | 0.7273 | 2.3012 | 0.0406 | 0.0399 | 34.673 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1939 | 0.348 | 2.225 | 0.0457 | 0.0308 | 31.427 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2634 | 0.5899 | 2.4767 | 0.0337 | 0.0236 | 31.754 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2464 | 0.5181 | 1.8401 | 0.085 | 0.0523 | 36.631 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1348 | 0.203 | 1.3883 | 0.1185 | 0.0776 | 35.501 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1728 | 0.2912 | 7.8774 | 0.0022 | 0.0012 | 32.756 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1718 | 0.2968 | 7.1359 | 0.003 | 0.0018 | 32.746 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.165 | 0.2926 | 6.5468 | 0.0024 | 0.0013 | 32.841 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1523 | 0.2513 | 6.3327 | 0.008 | 0.0061 | 32.851 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1543 | 0.2765 | 5.9929 | 0.0057 | 0.0042 | 32.68 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1535 | 0.2683 | 5.9172 | 0.0098 | 0.0079 | 32.791 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1502 | 0.2409 | 5.5327 | 0.0077 | 0.0062 | 32.747 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1669 | 0.274 | 5.2646 | 0.0063 | 0.0047 | 32.736 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1802 | 0.39 | 10.098 | 0.0034 | 0.0028 | 57.21 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1595 | 0.3412 | 8.9706 | 0.0028 | 0.0025 | 47.338 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1582 | 0.3207 | 7.0027 | 0.0034 | 0.0024 | 37.869 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1435 | 0.2447 | 5.2274 | 0.0016 | 0.001 | 30.868 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1455 | 0.2248 | 4.6243 | 0.0018 | 0.0012 | 21.637 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.1194 | 0.1806 | 4.385 | 0.002 | 0.0009 | 18.725 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.2466 | 0.2466 | 5.6069 | 0.004 | 0.0037 | 86.975 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.2083 | 0.2463 | 5.7706 | 0.0023 | 0.0012 | 65.772 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.194 | 0.2879 | 5.6467 | 0.0077 | 0.0059 | 43.747 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.145 | 0.2603 | 5.8212 | 0.0043 | 0.0028 | 28.035 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1483 | 0.3089 | 5.5365 | 0.0032 | 0.002 | 20.396 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1358 | 0.3076 | 5.6697 | 0.0027 | 0.0018 | 17.363 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1189 | 0.2641 | 5.787 | 0.0057 | 0.0047 | 17.527 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2034 | 0.2828 | 5.3907 | 0.0063 | 0.0026 | 55.19 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.18 | 0.2401 | 5.4371 | 0.01 | 0.007 | 49.592 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1775 | 0.2604 | 5.5195 | 0.003 | 0.002 | 45.76 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1632 | 0.2367 | 5.4347 | 0.0036 | 0.0034 | 42.629 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2303 | 0.363 | 5.4467 | 0.0019 | 0.0018 | 40.738 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1676 | 0.2561 | 5.8409 | 0.0026 | 0.0026 | 38.55 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1779 | 0.2665 | 19.59 | 0.0481 | 0.0407 | 36.603 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1552 | 0.228 | 6.6357 | 0.0002 | 0.0002 | 41.288 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1561 | 0.2304 | 6.3666 | 0.0028 | 0.0023 | 41.433 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1895 | 0.2764 | 5.9586 | 0.0035 | 0.0027 | 42.009 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1768 | 0.2653 | 5.6614 | 0.0057 | 0.0042 | 43.887 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2182 | 0.3255 | 6.154 | 0.0044 | 0.003 | 49.511 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2484 | 0.3494 | 8.2072 | 0.0096 | 0.0077 | 68.551 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3531 | 0.4968 | 9.0914 | 0.0078 | 0.0035 | 96.571 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1923 | 0.4456 | 2.308 | 0.0039 | 0.003 | 31.221 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2217 | 0.3472 | 1.9487 | 0.0122 | 0.0106 | 31.513 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2946 | 0.4312 | 1.9227 | 0.0313 | 0.0215 | 43.906 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3166 | 0.445 | 2.4497 | 0.1754 | 0.1014 | 78.522 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4588 | 0.5484 | 2.6066 | 0.3476 | 0.2207 | 110.98 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5556 | 1.7469 | 21.087 | 0.0276 | 0.0196 | 44.205 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3772 | 1.5393 | 10.019 | 0.0322 | 0.0253 | 43.376 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9097 | 1.0217 | 6.5494 | 0.021 | 0.0165 | 44.052 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7241 | 0.8069 | 3.9904 | 0.0157 | 0.0126 | 43.882 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3566 | 0.4019 | 2.1598 | 0.0063 | 0.0047 | 43.82 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1841 | 0.2053 | 2.0039 | 0.0036 | 0.0024 | 43.9 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1133 | 0.1369 | 1.7656 | 0.0046 | 0.0035 | 43.871 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2091 | 0.4228 | 2.4434 | 0.021 | 0.0142 | 33.662 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2542 | 0.5259 | 2.0864 | 0.0248 | 0.0184 | 34.584 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2593 | 0.5585 | 2.9869 | 0.0305 | 0.0208 | 34.44 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2574 | 0.4975 | 1.8632 | 0.0674 | 0.0364 | 34.395 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2709 | 0.6058 | 2.5905 | 0.0455 | 0.0249 | 33.888 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.6294 | 1.2377 | 2.4439 | 0.0938 | 0.0799 | 60.445 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.258 | 0.7297 | 1.2469 | 0.1085 | 0.0518 | 61.164 |
