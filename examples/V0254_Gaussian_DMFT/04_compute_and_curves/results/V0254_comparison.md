# V0254 macro and micro comparison

Gaussian DMFT integrates observables over the predicted field law. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2. Each microscopic replica uses one rollout of B transitions per update (CUDA paths = 1, horizon = B). The R replicas evolve independently. Their average estimates the observables after the update.

Of 104 conditions, 102 have a paired checkpoint and 2 have none. The count with exactly one checkpoint is 2. Numerical failures affected 0 conditions.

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
| All conditions | 104 | 0.1501 (102) | 0.4509 (102) | 5.6208 (102) | 0.01655 (102) | 0.01095 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.17325 (16) | 0.5354 (16) | 4.8019 (16) | 0.0271 (16) | 0.01815 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.18995 (20) | 0.7847 (20) | 4.8864 (20) | 0.02535 (20) | 0.0207 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.17915 (12) | 0.51105 (12) | 6.1646 (12) | 0.031 (12) | 0.018 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.1005 (14) | 0.286 (14) | 6.0391 (14) | 0.00465 (14) | 0.00335 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.109 (14) | 0.2783 (14) | 5.4876 (14) | 0.0032 (14) | 0.0029 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.1363 (12) | 0.3672 (12) | 6.494 (12) | 0.00755 (12) | 0.0056 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.18395 (14) | 0.5511 (14) | 6.541 (14) | 0.0233 (14) | 0.01535 (14) |

## Paired measurements by condition

[Atlas](V0254_all_conditions_atlas.png) · [All observables and event times](V0254_grid_all_conditions_metrics.csv) · [Contrast panels](V0254_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.115 | 0.2577 | 6.1872 | 0.0042 | 0.0036 | 15.806 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1229 | 0.3248 | 6.5487 | 0.0043 | 0.0029 | 15.847 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1025 | 0.2655 | 3.7643 | 0.0037 | 0.0023 | 15.054 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0647 | 0.2241 | 2.1592 | 0.0086 | 0.0049 | 12.122 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1413 | 0.4922 | 5.2194 | 0.0255 | 0.0269 | 24.181 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1796 | 0.4567 | 5.8805 | 0.0203 | 0.0168 | 24.169 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1791 | 0.4498 | 7.9608 | 0.0252 | 0.0177 | 24.472 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1383 | 0.5388 | 7.151 | 0.0287 | 0.0176 | 24.773 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3085 | 0.9677 | 2.7238 | 0.0816 | 0.0702 | 30.207 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1674 | 0.6108 | 2.9708 | 0.0455 | 0.0365 | 30.358 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2259 | 0.532 | 4.6659 | 0.0339 | 0.0306 | 30.806 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4681 | 1.0413 | 3.9003 | 0.1436 | 0.1013 | 27.907 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2462 | 0.7109 | 2.5816 | 0.0332 | 0.0208 | 30.203 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2125 | 0.8766 | 3.5013 | 0.0164 | 0.0186 | 30.273 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1611 | 1.2324 | 4.938 | 0.0591 | 0.0381 | 29.88 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2495 | 1.3791 | 5.1986 | 0.0364 | 0.0172 | 27.958 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0964 | 0.2311 | 5.6689 | 0.0056 | 0.0047 | 15.543 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1867 | 0.3915 | 6.8585 | 0.009 | 0.0074 | 18.536 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1587 | 0.5722 | 3.7744 | 0.0226 | 0.0197 | 29.679 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1932 | 0.5879 | 3.7002 | 0.0831 | 0.0715 | 29.45 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0872 | 0.2316 | 5.4036 | 0.0086 | 0.0071 | 15.171 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1597 | 0.4759 | 2.25 | 0.0381 | 0.0322 | 19.629 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1326 | 0.8442 | 1.8297 | 0.0452 | 0.0345 | 26.56 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2508 | 0.7252 | 2.902 | 0.0178 | 0.0121 | 26.816 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0995 | 0.2572 | 6.3921 | 0.0025 | 0.0014 | 16.157 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1792 | 0.4826 | 6.3665 | 0.015 | 0.012 | 25.095 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2361 | 0.9961 | 4.7461 | 0.0304 | 0.0217 | 31.298 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3166 | 1.2942 | 3.6649 | 0.0484 | 0.0417 | 30.955 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0997 | 0.2603 | 5.0268 | 0.0054 | 0.0036 | 16.604 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2178 | 0.9383 | 3.5398 | 0.0264 | 0.0101 | 25.805 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4382 | 2.622 | 4.1995 | 0.024 | 0.0222 | 32.342 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2132 | 1.7726 | 3.1258 | 0.0243 | 0.0178 | 31.177 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 486 | 2 | 10 | micro half split | 0.3335 | 1.1626 | 9.6352 | 0.5071 | 0.3025 | 24.115 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 757 | 4 | 16 | micro half split | 0.6927 | 1.2176 | 33.558 | 5.1279 | 4.0678 | 31.169 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 453 | 2 | 10 | micro half split | 0.2835 | 1.8275 | 10.324 | 4.2794 | 3.6997 | 41.107 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 220 | 1 | 5 | micro half split | 0.1512 | 4.6915 | 6.8941 | 2.2383 | 1.6998 | 16.961 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2098 | 0.5187 | 6.3394 | 0.0315 | 0.0153 | 23.02 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.163 | 0.4209 | 5.8767 | 0.0222 | 0.0108 | 23.001 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2052 | 0.5388 | 8.7259 | 0.0237 | 0.0101 | 24.493 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1807 | 0.6542 | 8.4244 | 0.0565 | 0.0685 | 23.497 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1863 | 0.452 | 7.4494 | 0.0196 | 0.0141 | 21.015 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1776 | 0.3842 | 5.9899 | 0.0307 | 0.0207 | 21.03 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1924 | 0.4885 | 8.6091 | 0.0204 | 0.0141 | 24.93 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1612 | 0.633 | 8.8404 | 0.0567 | 0.0409 | 22.196 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1775 | 0.5128 | 2.6481 | 0.0537 | 0.0461 | 25.586 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1658 | 0.5419 | 3.3229 | 0.018 | 0.0111 | 25.844 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2208 | 0.5093 | 2.929 | 0.0313 | 0.0359 | 30.315 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1074 | 0.2648 | 2.2095 | 0.1076 | 0.0792 | 28.912 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1156 | 0.2927 | 7.8933 | 0.0025 | 0.0016 | 15.796 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1179 | 0.3127 | 7.1085 | 0.0032 | 0.0021 | 16.041 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1092 | 0.2999 | 6.5024 | 0.0022 | 0.0012 | 16.2 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1082 | 0.2556 | 6.225 | 0.0076 | 0.0057 | 16.232 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1013 | 0.2844 | 5.8533 | 0.0058 | 0.0041 | 16.28 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0997 | 0.2569 | 5.6769 | 0.0089 | 0.0068 | 16.36 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1079 | 0.2439 | 5.3525 | 0.0071 | 0.0056 | 16.456 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1258 | 0.2876 | 5.0518 | 0.0059 | 0.0047 | 16.543 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.097 | 0.4123 | 9.9723 | 0.0135 | 0.0116 | 14.087 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.0842 | 0.3389 | 8.6573 | 0.0064 | 0.0055 | 11.473 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.0914 | 0.3238 | 6.858 | 0.0026 | 0.0019 | 14.523 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0974 | 0.2478 | 5.1538 | 0.0035 | 0.0026 | 15.68 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.0937 | 0.2281 | 4.5516 | 0.0024 | 0.0017 | 12.456 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0625 | 0.1804 | 4.3021 | 0.0016 | 0.0006 | 9.0984 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.1031 | 0.247 | 5.4869 | 0.0032 | 0.0028 | 16.039 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.1023 | 0.2475 | 5.6588 | 0.002 | 0.0008 | 16.089 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1146 | 0.2835 | 5.4882 | 0.008 | 0.0063 | 16.068 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1066 | 0.2731 | 5.5735 | 0.0037 | 0.0023 | 16.16 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1208 | 0.3227 | 5.37 | 0.0047 | 0.0034 | 16.301 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1159 | 0.3037 | 5.4181 | 0.0032 | 0.0023 | 16.592 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1114 | 0.2903 | 5.5229 | 0.0026 | 0.0022 | 17.025 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1179 | 0.3005 | 5.1453 | 0.0067 | 0.0036 | 18.238 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1153 | 0.2488 | 5.2441 | 0.0115 | 0.0082 | 16.501 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0945 | 0.2687 | 5.4013 | 0.0022 | 0.0012 | 15.467 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0937 | 0.2355 | 5.3776 | 0.0033 | 0.0032 | 14.828 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1203 | 0.3765 | 5.5525 | 0.003 | 0.003 | 14.497 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.099 | 0.2659 | 6.5297 | 0.0026 | 0.0031 | 14.65 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | micro half split | 0.064 | 0.9653 | 77.525 | 0.0003 | 0 | 6.3808 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0951 | 0.234 | 6.6372 | 0.0004 | 0.0003 | 14.748 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0943 | 0.231 | 6.3508 | 0.0029 | 0.0023 | 14.899 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.117 | 0.2803 | 5.8872 | 0.003 | 0.0022 | 15.319 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1011 | 0.267 | 5.5827 | 0.0063 | 0.0046 | 16.047 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1262 | 0.3321 | 6.0292 | 0.0039 | 0.0026 | 17.583 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1484 | 0.338 | 8.0151 | 0.0088 | 0.0068 | 20.875 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1967 | 0.5732 | 9.5687 | 0.0094 | 0.0066 | 25.254 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0547 | 0.3964 | 2.4896 | 0.0037 | 0.0029 | 8.3222 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1464 | 0.4046 | 3.1784 | 0.0093 | 0.0074 | 14.228 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1982 | 0.5212 | 7.186 | 0.0522 | 0.0384 | 20.215 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2864 | 0.5727 | 16.419 | 0.0674 | 0.0367 | 30.372 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5026 | 0.7875 | 20.876 | 0.2578 | 0.13 | 45.091 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3563 | 1.7591 | 20.036 | 0.0329 | 0.024 | 15.435 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1947 | 1.5347 | 9.5233 | 0.0314 | 0.0248 | 15.359 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.786 | 1.0165 | 6.2789 | 0.0167 | 0.0131 | 15.814 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6307 | 0.804 | 3.8628 | 0.0174 | 0.014 | 15.824 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3077 | 0.402 | 2.1602 | 0.0059 | 0.0045 | 15.788 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1607 | 0.2068 | 2.0288 | 0.0029 | 0.0019 | 15.837 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0901 | 0.1349 | 1.6766 | 0.0072 | 0.0057 | 15.798 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1643 | 0.5583 | 7.137 | 0.0203 | 0.0126 | 19.812 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1888 | 0.504 | 7.7202 | 0.0254 | 0.0217 | 20.423 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.149 | 0.4579 | 6.803 | 0.0212 | 0.0162 | 20.716 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1791 | 0.4554 | 7.7458 | 0.057 | 0.0435 | 20.862 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1664 | 0.5439 | 7.6018 | 0.0258 | 0.0145 | 20.87 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4398 | 1.1303 | 5.7494 | 0.0301 | 0.0182 | 32.612 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1447 | 0.6565 | 4.4834 | 0.041 | 0.0385 | 33.66 |
