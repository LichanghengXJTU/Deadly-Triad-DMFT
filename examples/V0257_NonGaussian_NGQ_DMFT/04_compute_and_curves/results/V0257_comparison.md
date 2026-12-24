# V0257 macro and micro comparison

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
| All conditions | 104 | 0.237 (100) | 1.1301 (100) | 5.1821 (100) | 0.0067 (100) | 0.0039 (100) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.318 (16) | 0.85725 (16) | 3.4053 (16) | 0.0348 (16) | 0.02445 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.41425 (20) | 5.2448 (20) | 4.7321 (20) | 0.02145 (20) | 0.00715 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.17215 (12) | 2.9754 (12) | 5.5727 (12) | 0.00405 (12) | 0 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.2151 (14) | 1.5417 (14) | 5.5126 (14) | 0.00375 (14) | 0.00075 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.21705 (12) | 0.92875 (12) | 5.5908 (12) | 0.0025 (12) | 0.0007 (12) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.32585 (12) | 0.75635 (12) | 5.475 (12) | 0.00595 (12) | 0.00425 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.18135 (14) | 2.2805 (14) | 5.6072 (14) | 0.0104 (14) | 0.0054 (14) |

## Paired measurements by condition

[Atlas](V0257_all_conditions_atlas.png) · [All observables and event times](V0257_grid_all_conditions_metrics.csv) · [Contrast panels](V0257_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2214 | 0.4053 | 6.0918 | 0.0036 | 0.003 | 28.301 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2376 | 0.4595 | 6.0068 | 0.0037 | 0.0023 | 28.346 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1877 | 0.3431 | 3.9006 | 0.0051 | 0.0038 | 28.087 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1788 | 0.3922 | 2.8639 | 0.0114 | 0.0074 | 27.452 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2561 | 0.933 | 5.3029 | 0.0282 | 0.0209 | 36.216 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2441 | 0.4566 | 3.2372 | 0.0111 | 0.0093 | 36.446 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3137 | 0.5822 | 3.77 | 0.0262 | 0.0205 | 40.54 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.244 | 0.7815 | 3.7522 | 0.0215 | 0.0173 | 37.928 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5214 | 1.376 | 3.3907 | 0.0739 | 0.0679 | 77.686 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4698 | 1.084 | 3.0126 | 0.052 | 0.0514 | 77.785 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5561 | 0.9457 | 3.8786 | 0.0599 | 0.042 | 71.763 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3742 | 0.5647 | 3.42 | 0.0691 | 0.0551 | 66.629 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4184 | 1.0947 | 3.0875 | 0.0662 | 0.0522 | 76.943 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4524 | 1.1277 | 3.1599 | 0.0518 | 0.0432 | 76.889 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5309 | 1.1973 | 1.8187 | 0.0457 | 0.0384 | 70.57 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3223 | 1.2532 | 3.3292 | 0.0414 | 0.028 | 67.028 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3129 | 0.4814 | 5.1711 | 0.0067 | 0.0057 | 61.372 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4401 | 0.8296 | 3.3469 | 0.0131 | 0.0109 | 49.71 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.8802 | 2.2967 | 4.9329 | 0.0688 | 0.0658 | 103.34 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.9387 | 1.4997 | 4.7904 | 0.0959 | 0.0902 | 103.05 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3911 | 0.8684 | 4.1715 | 0.0101 | 0.0086 | 54.494 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 4.011 | 7.4138 | 3.0918 | 0.0354 | 0.0295 | 345.81 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 3.7518 | 8.4444 | 3.8883 | 0.0614 | 0.0498 | 445.86 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 2.7317 | 8.6019 | 2.793 | 0.0185 | 0.013 | 439.89 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1836 | 0.3765 | 5.9347 | 0.0039 | 0.0021 | 24.443 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2629 | 0.6112 | 4.0741 | 0.0184 | 0.016 | 39.59 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7021 | 1.5213 | 4.1828 | 0.0484 | 0.0334 | 82.578 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.8708 | 2.2609 | 3.5768 | 0.0852 | 0.0814 | 79.96 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1264 | 3.0759 | 3.7944 | 0.0008 | 0 | 12.576 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1277 | 20.867 | 10.425 | 0.0128 | 0 | 12.657 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0942 | 21.095 | 19.518 | 0.0244 | 0 | 10.329 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0502 | 16.751 | 7.9343 | 0.004 | 0 | 6.7053 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.4835 | 14.875 | 4.6739 | 0.0051 | 0 | 30.807 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.4374 | 111.74 | 7.0808 | 0.0559 | 0 | 47.557 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.3274 | 74.308 | 7.1516 | 0.0281 | 0 | 44.996 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.2104 | 86.594 | 10.449 | 0.0287 | 0 | 22.951 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3771 | 0.8025 | 4.1512 | 0.0107 | 0.0109 | 42.159 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3373 | 0.7129 | 3.8456 | 0.0196 | 0.0167 | 42.037 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.384 | 1.0231 | 5.1393 | 0.0305 | 0.0191 | 46.171 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3852 | 0.8114 | 3.7886 | 0.0445 | 0.0362 | 44.008 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1252 | 2.353 | 6.8521 | 0.0034 | 0 | 12.983 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.164 | 3.0324 | 5.9524 | 0.0004 | 0 | 13.129 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1625 | 2.9184 | 6.0949 | 0.0005 | 0 | 14.246 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1803 | 3.1927 | 7.141 | 0.0022 | 0 | 14.065 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2595 | 48.788 | 7.381 | 0.0047 | 0 | 12.697 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1051 | 17.029 | 4.8556 | 0.0022 | 0 | 12.756 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1094 | 17.611 | 5.193 | 0.0023 | 0 | 12.622 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1116 | 18.048 | 6.1244 | 0.0253 | 0 | 12.173 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2153 | 0.4282 | 8.492 | 0.0026 | 0.0016 | 29.658 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1839 | 0.3682 | 6.804 | 0.0074 | 0.006 | 25.47 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2149 | 0.5805 | 6.0899 | 0.0035 | 0.0025 | 24.478 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2022 | 0.4834 | 6.0611 | 0.004 | 0.0026 | 26.039 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.198 | 0.5183 | 5.694 | 0.0061 | 0.0042 | 27.639 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.235 | 2.2981 | 5.3312 | 0.0054 | 0 | 16.622 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1523 | 2.3488 | 4.7076 | 0.0051 | 0 | 14.022 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1465 | 3.5261 | 4.2361 | 0.0012 | 0 | 12.74 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.2542 | 6.5156 | 4.9566 | 0.0072 | 0.004 | 28.925 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.2162 | 5.3298 | 4.5841 | 0.0035 | 0.001 | 21.298 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 55 | 1 | 2 | theoretical horizon | 0.2196 | 3.9603 | 3.9858 | 0.004 | 0.0003 | 15.209 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1318 | 1.6119 | 4.3297 | 0.0012 | 0.0005 | 13.415 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.2199 | 1.4714 | 14.915 | 0.0008 | 0.0001 | 17.678 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 50 | 1 | 1 | theoretical horizon | 0.2231 | 1.0352 | 9.3196 | 0.0001 | 0 | 25.849 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.4647 | 0.4647 | 5.5242 | 0.0036 | 0.003 | 156.53 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.2768 | 0.4923 | 5.5292 | 0.0067 | 0.0052 | 38.584 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2364 | 0.5241 | 5.4667 | 0.0067 | 0.0048 | 31.628 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 40 | 1 | 1 | theoretical horizon | 0.18 | 2.4616 | 5.7613 | 0.0051 | 0 | 12.698 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 20 | 1 | 1 | theoretical horizon | 0.1096 | 2.1432 | 8.6771 | 0 | 0 | 10.162 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 10 | 1 | 1 | theoretical horizon | 0.077 | 2.0921 | 18.641 | 0.0003 | 0 | 9.3322 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.4305 | 2.4258 | 9.4276 | 0.0027 | 0 | 40.533 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 30 | 1 | 1 | theoretical horizon | 0.2814 | 1.6639 | 5.4741 | 0.0015 | 0 | 28.551 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2085 | 0.4812 | 5.6525 | 0.0023 | 0.0014 | 28.465 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1886 | 0.394 | 5.1357 | 0.0054 | 0.0051 | 25.288 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2256 | 0.6261 | 5.1424 | 0.0021 | 0.002 | 24.119 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.1568 | 1.2314 | 17.657 | 0.0008 | 0 | 16.36 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1548 | 0.4318 | 5.3747 | 0.0003 | 0.0002 | 19.103 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.14 | 0.3216 | 5.5753 | 0.0023 | 0.0018 | 19.833 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.233 | 0.4268 | 5.0342 | 0.0053 | 0.0042 | 23.657 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2076 | 0.4744 | 5.6327 | 0.0056 | 0.0043 | 28.853 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3353 | 0.7984 | 7.491 | 0.0059 | 0.0035 | 36.576 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4437 | 0.8003 | 9.7076 | 0.0061 | 0.0033 | 63.206 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6776 | 1.1154 | 10.917 | 0.0095 | 0.008 | 100.89 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2725 | 0.8845 | 3.7189 | 0.0015 | 0.0012 | 42.786 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3164 | 0.7391 | 4.0773 | 0.006 | 0.0054 | 45.19 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3846 | 0.7736 | 3.9 | 0.0187 | 0.0139 | 45.746 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3698 | 0.7028 | 4.0697 | 0.0666 | 0.0522 | 46.572 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4451 | 0.9327 | 6.4129 | 0.1139 | 0.1009 | 48.575 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.7148 | 2.0391 | 11.399 | 0.0393 | 0.0287 | 28.474 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3903 | 1.6907 | 5.5908 | 0.0373 | 0.0297 | 27.942 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9275 | 1.1325 | 4.5613 | 0.0215 | 0.0171 | 28.094 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7153 | 0.8477 | 2.8596 | 0.0183 | 0.0148 | 28.21 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3601 | 0.4295 | 2.1602 | 0.0084 | 0.0065 | 28.233 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2131 | 0.3336 | 2.294 | 0.0036 | 0.0022 | 28.171 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1338 | 0.1945 | 1.7959 | 0.0124 | 0.0101 | 28.066 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.104 | 2.5219 | 6.2022 | 0.0016 | 0.0015 | 11.825 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1916 | 4.5026 | 5.8879 | 0.0136 | 0.0033 | 11.997 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1319 | 3.1691 | 5.6236 | 0.0048 | 0.0007 | 12.014 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1258 | 2.9693 | 6.8688 | 0.0046 | 0.0043 | 12.093 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1071 | 2.5974 | 5.7401 | 0.0053 | 0.0043 | 11.784 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1413 | 3.9921 | 6.2668 | 0.0229 | 0.0175 | 15.586 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1711 | 4.616 | 3.9916 | 0.0084 | 0.0001 | 16.453 |
