# V0259 macro and micro comparison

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
| All conditions | 104 | 0.1292 (100) | 1.1587 (100) | 5.1264 (100) | 0.0068 (100) | 0.0035 (100) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.15235 (16) | 0.8202 (16) | 3.0694 (16) | 0.0355 (16) | 0.0291 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.1303 (20) | 5.859 (20) | 4.7011 (20) | 0.0156 (20) | 0.0073 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.04265 (12) | 2.861 (12) | 5.2824 (12) | 0.00455 (12) | 0 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.0637 (14) | 1.7045 (14) | 5.6593 (14) | 0.0039 (14) | 0.0006 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.08515 (12) | 1.1255 (12) | 5.6776 (12) | 0.0026 (12) | 0.0009 (12) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.1688 (12) | 0.86435 (12) | 5.239 (12) | 0.0061 (12) | 0.0044 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.07395 (14) | 2.4012 (14) | 4.921 (14) | 0.0116 (14) | 0.00615 (14) |

## Paired measurements by condition

[Atlas](V0259_all_conditions_atlas.png) · [All observables and event times](V0259_grid_all_conditions_metrics.csv) · [Contrast panels](V0259_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1522 | 0.4147 | 6.1152 | 0.0042 | 0.0035 | 16.849 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1608 | 0.4654 | 6.0111 | 0.0038 | 0.0024 | 16.854 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1322 | 0.3484 | 3.9403 | 0.0048 | 0.0035 | 16.427 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1051 | 0.3997 | 2.9226 | 0.0112 | 0.0072 | 14.77 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1519 | 0.9965 | 5.1441 | 0.0594 | 0.0459 | 22.224 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1538 | 0.6199 | 3.5283 | 0.014 | 0.0065 | 22.283 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1751 | 0.7964 | 4.0335 | 0.0321 | 0.0271 | 23.545 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1448 | 0.844 | 3.0378 | 0.0615 | 0.0496 | 24.32 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1724 | 1.1564 | 3.0154 | 0.0591 | 0.0552 | 23.777 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1571 | 0.9359 | 2.7554 | 0.0399 | 0.0386 | 23.909 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1883 | 0.7216 | 2.8902 | 0.0348 | 0.0294 | 25.203 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1517 | 0.6744 | 2.7954 | 0.0487 | 0.0393 | 23.794 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1483 | 0.9973 | 3.0127 | 0.0539 | 0.0427 | 23.846 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1525 | 1.0517 | 3.101 | 0.034 | 0.0288 | 23.877 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.198 | 1.1611 | 1.6276 | 0.0406 | 0.0317 | 24.816 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.122 | 1.1986 | 3.3284 | 0.0362 | 0.0256 | 23.966 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1343 | 0.482 | 5.2076 | 0.007 | 0.0059 | 14.576 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1734 | 1.1998 | 3.4953 | 0.0235 | 0.0214 | 21.219 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1476 | 2.0515 | 4.9111 | 0.0525 | 0.0507 | 18.984 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1795 | 1.4186 | 4.62 | 0.0836 | 0.0788 | 18.96 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1245 | 0.8813 | 4.2558 | 0.0101 | 0.0087 | 14.775 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2158 | 8.2971 | 3.1791 | 0.0403 | 0.033 | 18.436 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1192 | 8.3781 | 4.0062 | 0.0571 | 0.0465 | 12.707 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.085 | 8.487 | 2.869 | 0.0191 | 0.0134 | 12.735 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1364 | 0.3942 | 5.9155 | 0.0039 | 0.0021 | 18.216 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2057 | 0.915 | 4.7821 | 0.0405 | 0.0261 | 23.531 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2294 | 1.4683 | 4.0836 | 0.0312 | 0.0247 | 25.433 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3145 | 1.9426 | 3.5418 | 0.0837 | 0.08 | 25.175 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0369 | 3.4208 | 3.6843 | 0.0008 | 0 | 3.5151 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0273 | 18.99 | 6.4903 | 0.0033 | 0 | 2.5233 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0209 | 20.715 | 15.129 | 0.0038 | 0 | 1.9681 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0191 | 21.91 | 5.5274 | 0.0001 | 0 | 1.966 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.1968 | 15.081 | 4.4298 | 0.0065 | 0 | 13.522 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.1263 | 85.842 | 5.8599 | 0.0196 | 0 | 10.763 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.075 | 65.318 | 6.8293 | 0.0074 | 0 | 8.6389 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.0711 | 71.177 | 7.0554 | 0.0121 | 0 | 8.6699 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2245 | 0.928 | 4.1227 | 0.0325 | 0.0279 | 23.065 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1971 | 0.9527 | 4.0953 | 0.0231 | 0.0189 | 23.043 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2053 | 1.0879 | 4.916 | 0.0868 | 0.0641 | 24.488 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2105 | 0.8717 | 3.1142 | 0.0835 | 0.073 | 24.601 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0359 | 2.496 | 5.9507 | 0.0023 | 0 | 3.6497 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0415 | 2.8274 | 5.6013 | 0.0031 | 0 | 3.6747 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0438 | 2.8946 | 6.3219 | 0.0021 | 0 | 3.9872 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0506 | 3.2007 | 6.4742 | 0.0049 | 0 | 4.0563 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.031 | 21.235 | 5.1086 | 0.0042 | 0 | 2.5405 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0229 | 15.68 | 4.7109 | 0.0001 | 0 | 2.5335 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0269 | 16.96 | 5.4561 | 0.001 | 0 | 2.5016 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0216 | 13.585 | 7.2923 | 0.0106 | 0 | 2.4188 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1455 | 0.4377 | 8.5174 | 0.003 | 0.0019 | 16.974 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1324 | 0.3695 | 6.8038 | 0.0069 | 0.0055 | 17.916 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1435 | 0.5753 | 6.042 | 0.0035 | 0.0025 | 18.235 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.148 | 0.4928 | 6.0358 | 0.0048 | 0.0033 | 18.21 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1376 | 0.5196 | 5.653 | 0.0065 | 0.0045 | 18.092 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0693 | 2.5831 | 5.6656 | 0.0059 | 0 | 4.5179 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0423 | 2.4949 | 4.882 | 0.0048 | 0 | 3.8638 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0387 | 3.5747 | 3.9477 | 0.0009 | 0 | 3.5424 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.0692 | 8.1215 | 4.4172 | 0.0071 | 0.0023 | 7.306 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.0494 | 5.5752 | 4.411 | 0.0035 | 0.0007 | 5.3115 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 55 | 1 | 2 | theoretical horizon | 0.0582 | 4.7585 | 4.1742 | 0.0043 | 0.0003 | 3.7079 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0347 | 1.9284 | 4.4604 | 0.0013 | 0.0005 | 3.1636 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0491 | 1.4806 | 14.712 | 0.0008 | 0.0001 | 3.9877 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 50 | 1 | 1 | theoretical horizon | 0.0503 | 1.0394 | 9.3 | 0.0001 | 0 | 5.826 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.1406 | 0.4747 | 5.5599 | 0.0038 | 0.0033 | 16.513 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.1517 | 0.5086 | 5.6054 | 0.0067 | 0.0052 | 16.56 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1508 | 0.5456 | 5.5762 | 0.0077 | 0.0057 | 16.584 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 40 | 1 | 1 | theoretical horizon | 0.0531 | 2.4131 | 5.7497 | 0.0048 | 0 | 3.9862 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 20 | 1 | 1 | theoretical horizon | 0.0469 | 2.2296 | 7.9614 | 0.0007 | 0 | 4.4076 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 10 | 1 | 1 | theoretical horizon | 0.047 | 2.3911 | 17.723 | 0.0006 | 0 | 5.2732 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.0614 | 2.543 | 9.0498 | 0.0025 | 0 | 5.9738 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 30 | 1 | 1 | theoretical horizon | 0.0434 | 1.8921 | 5.4978 | 0.0015 | 0 | 4.1619 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1187 | 0.5089 | 5.7832 | 0.0027 | 0.0018 | 14.757 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1089 | 0.4026 | 5.1857 | 0.0054 | 0.0051 | 12.354 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1187 | 0.6348 | 5.4707 | 0.002 | 0.0019 | 11.898 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.0278 | 1.6162 | 27.397 | 0.0008 | 0 | 2.8087 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0944 | 0.4883 | 5.3758 | 0.0002 | 0.0001 | 10.734 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.092 | 0.3508 | 5.5945 | 0.0025 | 0.0019 | 11.198 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1527 | 0.4379 | 5.1023 | 0.0057 | 0.0046 | 13.281 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1321 | 0.4911 | 5.6918 | 0.0055 | 0.0042 | 16.388 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2088 | 0.7892 | 7.4575 | 0.0058 | 0.0034 | 22.478 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2925 | 0.7875 | 9.8149 | 0.0064 | 0.0034 | 32.223 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4157 | 1.1285 | 10.921 | 0.0097 | 0.0079 | 42.345 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0435 | 1.0615 | 3.9032 | 0.0026 | 0.0018 | 5.5135 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1083 | 0.9395 | 4.1331 | 0.0143 | 0.0125 | 13.188 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1849 | 0.9629 | 4.1222 | 0.0283 | 0.0234 | 22.083 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2532 | 1.0091 | 4.0091 | 0.169 | 0.1284 | 33.76 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3607 | 1.1959 | 4.535 | 0.1032 | 0.0812 | 45.697 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.4298 | 2.0384 | 10.942 | 0.0388 | 0.0282 | 16.775 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1547 | 1.6934 | 5.398 | 0.0379 | 0.0303 | 16.524 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.77 | 1.1341 | 4.4731 | 0.021 | 0.0167 | 16.815 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.599 | 0.8474 | 2.8324 | 0.0169 | 0.0136 | 16.9 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3014 | 0.4325 | 2.0977 | 0.0086 | 0.0067 | 16.841 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1615 | 0.3447 | 2.3573 | 0.004 | 0.0025 | 16.829 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1026 | 0.1994 | 1.8079 | 0.0128 | 0.0105 | 16.834 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0259 | 2.764 | 6.5071 | 0.0018 | 0.0014 | 2.8888 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0453 | 4.6788 | 5.4818 | 0.0118 | 0.0013 | 2.9117 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0357 | 3.8082 | 5.7779 | 0.002 | 0.0011 | 2.9094 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.039 | 4.0739 | 5.7862 | 0.0046 | 0.0045 | 2.9099 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0267 | 2.8679 | 5.369 | 0.0074 | 0.0056 | 2.8703 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0275 | 3.4678 | 3.7186 | 0.0114 | 0.0107 | 3.0892 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0392 | 4.7331 | 3.6733 | 0.0153 | 0.0014 | 3.2109 |
