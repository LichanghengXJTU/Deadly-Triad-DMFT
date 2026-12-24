# V0255 macro and micro comparison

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
| All conditions | 104 | 0.23035 (100) | 1.1284 (100) | 5.1411 (100) | 0.00665 (100) | 0.0038 (100) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.3524 (16) | 0.75735 (16) | 3.0398 (16) | 0.0346 (16) | 0.0294 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.3791 (20) | 5.5442 (20) | 4.6577 (20) | 0.0158 (20) | 0.0072 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.1548 (12) | 2.8223 (12) | 5.5173 (12) | 0.00455 (12) | 0 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.2086 (14) | 1.5434 (14) | 5.7028 (14) | 0.0037 (14) | 0.0007 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.2159 (12) | 0.92695 (12) | 5.6161 (12) | 0.00245 (12) | 0.0007 (12) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.4055 (12) | 0.8291 (12) | 5.2121 (12) | 0.0061 (12) | 0.0044 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.1727 (14) | 2.2249 (14) | 4.9938 (14) | 0.01165 (14) | 0.0061 (14) |

## Paired measurements by condition

[Atlas](V0255_all_conditions_atlas.png) · [All observables and event times](V0255_grid_all_conditions_metrics.csv) · [Contrast panels](V0255_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.221 | 0.4059 | 6.0957 | 0.0037 | 0.0031 | 28.216 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2381 | 0.4612 | 6.0046 | 0.0038 | 0.0023 | 28.253 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1881 | 0.3436 | 3.92 | 0.0051 | 0.0037 | 27.99 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1782 | 0.3931 | 2.8818 | 0.0115 | 0.0074 | 27.334 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2785 | 0.9337 | 5.2458 | 0.0519 | 0.0404 | 43.124 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2958 | 0.5431 | 3.3162 | 0.0119 | 0.006 | 43.368 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3734 | 0.7438 | 3.9267 | 0.0274 | 0.0229 | 46.211 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2499 | 0.7709 | 3.4504 | 0.0514 | 0.0404 | 43.228 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4757 | 1.1055 | 2.855 | 0.058 | 0.0544 | 72.293 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4135 | 0.88 | 2.5953 | 0.0384 | 0.0375 | 72.276 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4252 | 0.6518 | 2.7351 | 0.0342 | 0.0297 | 67.769 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3985 | 0.5815 | 2.521 | 0.0449 | 0.0367 | 62.464 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3954 | 0.9295 | 2.8613 | 0.049 | 0.0389 | 74.223 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4034 | 1.0579 | 2.9323 | 0.0346 | 0.0291 | 74.215 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5148 | 1.1783 | 1.4028 | 0.0438 | 0.0358 | 68.562 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3314 | 1.2618 | 3.1473 | 0.0346 | 0.0248 | 64.996 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3113 | 0.4791 | 5.1861 | 0.0067 | 0.0057 | 61.343 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.6458 | 1.212 | 3.4489 | 0.0214 | 0.0192 | 67.896 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.7758 | 2.0271 | 4.8573 | 0.0523 | 0.0504 | 95.913 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.8666 | 1.3987 | 4.5696 | 0.0829 | 0.0781 | 97.114 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3918 | 0.87 | 4.2091 | 0.0101 | 0.0087 | 54.169 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 4.7102 | 8.5313 | 3.1224 | 0.0397 | 0.0326 | 400.22 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 3.6031 | 8.1132 | 3.9558 | 0.0573 | 0.0467 | 423.9 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 2.6583 | 8.3902 | 2.7507 | 0.0195 | 0.0139 | 424.64 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1837 | 0.3794 | 5.9329 | 0.0039 | 0.0022 | 24.347 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3664 | 0.6906 | 4.7457 | 0.0311 | 0.0188 | 44.776 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6616 | 1.3936 | 3.9047 | 0.0294 | 0.0223 | 74.28 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7934 | 2.0997 | 3.2931 | 0.0785 | 0.075 | 76.287 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1225 | 2.9751 | 3.5272 | 0.0008 | 0 | 12.336 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0709 | 13.504 | 6.7491 | 0.0033 | 0 | 7.9964 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0628 | 17.291 | 20.355 | 0.0038 | 0 | 5.2015 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.047 | 18.031 | 6.6533 | 0.0001 | 0 | 5.2419 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.4625 | 14.64 | 4.5181 | 0.0065 | 0 | 29.005 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.2252 | 102.56 | 6.5283 | 0.0196 | 0 | 21.029 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.1308 | 103.29 | 8.7175 | 0.0074 | 0 | 14.13 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.1226 | 90.32 | 9.1105 | 0.0121 | 0 | 14.182 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4478 | 0.8599 | 3.9014 | 0.0276 | 0.0248 | 47.989 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3915 | 0.7369 | 3.8183 | 0.0221 | 0.0181 | 47.981 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4018 | 1.0363 | 4.8187 | 0.0748 | 0.0551 | 51.128 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4103 | 0.8297 | 3.0908 | 0.0777 | 0.0679 | 48.319 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1209 | 2.273 | 5.8465 | 0.0023 | 0 | 12.447 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.15 | 2.7732 | 5.7111 | 0.0031 | 0 | 12.484 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1596 | 2.8714 | 6.4493 | 0.0021 | 0 | 13.709 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1841 | 3.2633 | 7.0256 | 0.0049 | 0 | 13.502 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1092 | 20.564 | 5.3235 | 0.0042 | 0 | 8.056 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0634 | 11.672 | 4.7545 | 0.0001 | 0 | 8.0592 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0692 | 11.989 | 5.7544 | 0.001 | 0 | 7.9115 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0433 | 7.87 | 8.1562 | 0.0106 | 0 | 7.5176 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2159 | 0.4297 | 8.4487 | 0.0026 | 0.0016 | 29.56 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1826 | 0.3649 | 6.7988 | 0.0073 | 0.0058 | 25.354 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.213 | 0.5698 | 6.0771 | 0.0034 | 0.0024 | 24.381 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2023 | 0.4809 | 6.0812 | 0.0041 | 0.0028 | 25.911 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1952 | 0.5057 | 5.7125 | 0.0057 | 0.0039 | 27.48 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.2509 | 2.4538 | 5.6931 | 0.0059 | 0 | 16.452 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1435 | 2.2166 | 4.5178 | 0.0048 | 0 | 13.787 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.141 | 3.4106 | 3.8473 | 0.0009 | 0 | 12.465 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.2458 | 6.3827 | 4.5934 | 0.0074 | 0.004 | 28.378 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.2042 | 5.0826 | 4.2817 | 0.0034 | 0.001 | 20.925 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 55 | 1 | 2 | theoretical horizon | 0.2278 | 4.1068 | 3.8977 | 0.004 | 0.0002 | 15.008 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1321 | 1.6168 | 4.3191 | 0.0013 | 0.0004 | 13.29 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.2198 | 1.4701 | 14.945 | 0.0008 | 0.0001 | 17.643 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 50 | 1 | 1 | theoretical horizon | 0.2231 | 1.0352 | 9.3184 | 0.0001 | 0 | 25.837 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.4639 | 0.4639 | 5.5546 | 0.0036 | 0.003 | 156.53 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.2762 | 0.4925 | 5.5445 | 0.0066 | 0.0052 | 38.53 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2357 | 0.5257 | 5.5215 | 0.0068 | 0.0048 | 31.44 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 40 | 1 | 1 | theoretical horizon | 0.1702 | 2.3306 | 5.9086 | 0.0048 | 0 | 12.466 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 20 | 1 | 1 | theoretical horizon | 0.1078 | 2.1078 | 8.576 | 0.0007 | 0 | 9.8326 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 10 | 1 | 1 | theoretical horizon | 0.0733 | 1.9977 | 20.168 | 0.0006 | 0 | 8.9066 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.429 | 2.4161 | 9.4632 | 0.0025 | 0 | 40.461 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 30 | 1 | 1 | theoretical horizon | 0.2814 | 1.6639 | 5.5264 | 0.0015 | 0 | 28.495 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2085 | 0.48 | 5.6776 | 0.0024 | 0.0014 | 28.358 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1889 | 0.3962 | 5.1673 | 0.0054 | 0.0051 | 25.207 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2233 | 0.6152 | 5.115 | 0.002 | 0.0019 | 24.057 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.1577 | 1.2387 | 17.818 | 0.0008 | 0 | 16.321 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1547 | 0.4317 | 5.3741 | 0.0003 | 0.0002 | 19.102 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.14 | 0.3217 | 5.5822 | 0.0023 | 0.0019 | 19.824 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2329 | 0.4263 | 5.0501 | 0.0056 | 0.0045 | 23.589 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2076 | 0.4725 | 5.6386 | 0.0056 | 0.0043 | 28.707 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3313 | 0.7737 | 7.498 | 0.0059 | 0.0034 | 36.348 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4398 | 0.7861 | 9.7756 | 0.0063 | 0.0033 | 62.714 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6791 | 1.1242 | 10.876 | 0.0093 | 0.0078 | 99.833 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4017 | 1.0003 | 3.6448 | 0.0025 | 0.0017 | 53.622 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4093 | 0.8825 | 3.9216 | 0.014 | 0.0123 | 56.449 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4413 | 0.9066 | 3.8706 | 0.0252 | 0.0212 | 56.694 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4396 | 0.8721 | 3.8639 | 0.1427 | 0.1085 | 56.893 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4942 | 1.0171 | 4.186 | 0.0771 | 0.0567 | 57.853 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.7137 | 2.0379 | 11.407 | 0.0391 | 0.0285 | 28.375 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3904 | 1.69 | 5.5862 | 0.0371 | 0.0296 | 27.85 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9277 | 1.1326 | 4.5851 | 0.0218 | 0.0173 | 28.001 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7151 | 0.8469 | 2.8702 | 0.0183 | 0.0148 | 28.116 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3603 | 0.4295 | 2.1583 | 0.0085 | 0.0066 | 28.144 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2134 | 0.3339 | 2.2908 | 0.004 | 0.0026 | 28.083 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1344 | 0.1961 | 1.7996 | 0.0124 | 0.0102 | 27.993 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0993 | 2.4119 | 6.5752 | 0.0017 | 0.0014 | 11.639 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1756 | 4.1335 | 5.6386 | 0.0118 | 0.0012 | 11.708 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1307 | 3.1524 | 5.5689 | 0.0021 | 0.0011 | 11.73 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1396 | 3.3024 | 5.8135 | 0.0045 | 0.0045 | 11.727 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1096 | 2.6678 | 5.4024 | 0.0075 | 0.0056 | 11.519 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1135 | 3.2184 | 3.7239 | 0.0115 | 0.0107 | 12.761 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1698 | 4.6052 | 3.6345 | 0.0153 | 0.0014 | 13.395 |
