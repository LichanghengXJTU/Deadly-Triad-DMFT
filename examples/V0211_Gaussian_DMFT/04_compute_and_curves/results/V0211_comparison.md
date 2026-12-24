# V0211 macro and micro comparison

Gaussian DMFT integrates observables over the predicted field law. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2. The Gaussian auxiliary update in Step 08 matches the first two conditional moments. In cells with a zero-reward atom, Step 10 uses the sampled reward to separate paths that have only seen zero rewards from paths that have seen a nonzero reward. The solver carries the two masses and their moments separately.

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
| All conditions | 104 | 0.08355 (102) | 0.2087 (102) | 3.9671 (102) | 0.01725 (102) | 0.0118 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.09055 (16) | 0.30355 (16) | 3.3898 (16) | 0.02765 (16) | 0.0183 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.10525 (20) | 0.4803 (20) | 4.3756 (20) | 0.02775 (20) | 0.02315 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.087 (12) | 0.2178 (12) | 15.751 (12) | 0.03665 (12) | 0.0234 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.07265 (14) | 0.17 (14) | 3.891 (14) | 0.00575 (14) | 0.00445 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.0717 (14) | 0.17305 (14) | 3.4119 (14) | 0.00305 (14) | 0.00225 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.06965 (12) | 0.1857 (12) | 4.7832 (12) | 0.00525 (12) | 0.0045 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.12205 (14) | 0.3281 (14) | 3.5106 (14) | 0.0268 (14) | 0.01875 (14) |

## Paired measurements by condition

[Atlas](V0211_all_conditions_atlas.png) · [All observables and event times](V0211_grid_all_conditions_metrics.csv) · [Contrast panels](V0211_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0708 | 0.1672 | 4.6896 | 0.002 | 0.0012 | 9.6273 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0685 | 0.1707 | 4.7235 | 0.0013 | 0.0006 | 9.6679 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0572 | 0.138 | 3.7105 | 0.0061 | 0.0043 | 9.3547 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0558 | 0.1465 | 2.171 | 0.007 | 0.0052 | 8.1431 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0846 | 0.1932 | 19.011 | 0.0198 | 0.0146 | 11.377 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0813 | 0.1962 | 18.793 | 0.0097 | 0.0044 | 11.425 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0902 | 0.198 | 12.518 | 0.0202 | 0.0188 | 10.535 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0836 | 0.2751 | 19.704 | 0.0397 | 0.0269 | 9.9875 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1076 | 0.5915 | 3.5699 | 0.0303 | 0.0214 | 17.488 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1438 | 0.5146 | 3.2097 | 0.083 | 0.0673 | 17.451 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1135 | 0.369 | 2.9754 | 0.047 | 0.0395 | 13.858 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1405 | 0.6048 | 2.3867 | 0.0743 | 0.0749 | 14.394 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1081 | 0.4938 | 3.0389 | 0.0251 | 0.0216 | 17.113 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1424 | 0.5003 | 3.2049 | 0.0439 | 0.039 | 17.16 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.111 | 0.7113 | 2.8961 | 0.0302 | 0.0178 | 13.642 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0909 | 0.332 | 2.174 | 0.0318 | 0.0158 | 14.017 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0517 | 0.1275 | 4.6443 | 0.0016 | 0.0012 | 8.9579 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0653 | 0.163 | 21.635 | 0.0166 | 0.01 | 10.492 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1403 | 0.487 | 2.7677 | 0.0368 | 0.037 | 14.935 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1111 | 0.5008 | 3.0961 | 0.0311 | 0.0262 | 14.848 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0555 | 0.1393 | 4.457 | 0.0043 | 0.0037 | 8.6301 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0595 | 0.1701 | 12.318 | 0.0209 | 0.0198 | 9.8403 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0733 | 0.3563 | 2.812 | 0.0263 | 0.0258 | 12.869 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1001 | 0.4736 | 2.546 | 0.0136 | 0.0089 | 12.833 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.082 | 0.1809 | 4.2942 | 0.0033 | 0.0024 | 10.198 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0838 | 0.2027 | 18.202 | 0.0235 | 0.013 | 12.191 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1542 | 0.8119 | 3.3055 | 0.044 | 0.038 | 18.392 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1312 | 0.6046 | 3.311 | 0.0292 | 0.0243 | 18.021 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0642 | 0.1717 | 2.6916 | 0.0104 | 0.0076 | 10.67 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0883 | 0.2171 | 12.525 | 0.082 | 0.0531 | 12.385 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1104 | 0.6018 | 3.1892 | 0.0206 | 0.0132 | 16.982 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1142 | 0.5597 | 3.0493 | 0.0357 | 0.022 | 16.568 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 550 | 3 | 12 | micro half split | 0.5516 | 1.1861 | 18.441 | 0.1255 | 0.0468 | 38.002 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 363 | 2 | 8 | micro half split | 2.4591 | 4.1433 | 11.578 | 3.0863 | 2.6478 | 41.46 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 331 | 2 | 7 | micro half split | 1.0298 | 5.3193 | 6.5102 | 3.3985 | 2.9549 | 62.27 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 639 | 3 | 13 | micro half split | 3.4751 | 5.9937 | 14.52 | 3.9114 | 3.4791 | 69.553 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0835 | 0.2489 | 17.847 | 0.0679 | 0.0452 | 12.214 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0774 | 0.2153 | 18.362 | 0.0284 | 0.0152 | 12.197 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0851 | 0.2309 | 13.74 | 0.0338 | 0.0231 | 11.503 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0892 | 0.182 | 19.111 | 0.0243 | 0.0153 | 11.13 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0889 | 0.2408 | 17.762 | 0.0241 | 0.0158 | 12.278 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0992 | 0.2203 | 18.093 | 0.0325 | 0.0213 | 12.295 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0689 | 0.181 | 13.684 | 0.0395 | 0.0237 | 11.69 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0694 | 0.1293 | 18.102 | 0.0282 | 0.022 | 11.294 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0713 | 0.2007 | 12.455 | 0.0743 | 0.065 | 12.433 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1082 | 0.2475 | 12.814 | 0.0741 | 0.0485 | 12.418 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1577 | 0.3207 | 11.37 | 0.0974 | 0.0716 | 12.213 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1016 | 0.2012 | 11.261 | 0.0458 | 0.053 | 12.39 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0777 | 0.1785 | 7.34 | 0.0047 | 0.0037 | 9.8398 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0808 | 0.2303 | 5.4986 | 0.0048 | 0.0037 | 10.03 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0614 | 0.1526 | 4.2939 | 0.0016 | 0.0006 | 10.185 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0687 | 0.164 | 3.9444 | 0.0068 | 0.0053 | 10.265 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0758 | 0.1752 | 3.6966 | 0.0073 | 0.0059 | 10.345 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0685 | 0.1648 | 3.3306 | 0.002 | 0.0016 | 10.449 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0965 | 0.2064 | 3.5442 | 0.0079 | 0.0064 | 10.555 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0753 | 0.1535 | 2.5116 | 0.0072 | 0.0056 | 10.681 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1119 | 0.3947 | 9.7414 | 0.0112 | 0.009 | 13.849 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1129 | 0.3931 | 4.1922 | 0.0035 | 0.0014 | 12.503 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.07 | 0.2622 | 3.1723 | 0.0067 | 0.0056 | 11.095 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.066 | 0.1592 | 3.1986 | 0.0069 | 0.0052 | 9.8544 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.0445 | 0.1291 | 3.9044 | 0.0015 | 0.0009 | 6.8178 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0428 | 0.124 | 3.8775 | 0.0022 | 0.0013 | 4.8185 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.0576 | 0.135 | 3.3242 | 0.0034 | 0.0024 | 9.7673 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.075 | 0.1549 | 3.5047 | 0.0019 | 0.001 | 9.7724 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0883 | 0.187 | 3.4266 | 0.0018 | 0.001 | 9.8713 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.0738 | 0.1843 | 3.3972 | 0.0033 | 0.0022 | 10.053 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.0696 | 0.1813 | 3.3735 | 0.0033 | 0.0023 | 10.401 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.0672 | 0.1685 | 3.1445 | 0.0021 | 0.0016 | 11.08 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1177 | 0.2634 | 2.5446 | 0.0022 | 0.0013 | 11.951 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0747 | 0.217 | 2.3571 | 0.0061 | 0.0037 | 14.178 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0626 | 0.1671 | 3.1662 | 0.0072 | 0.0052 | 11.284 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0757 | 0.1776 | 3.4455 | 0.0034 | 0.0027 | 9.4116 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0518 | 0.1297 | 4.7988 | 0.0012 | 0.0009 | 8.3225 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0534 | 0.1447 | 4.5708 | 0.0028 | 0.0027 | 8.0821 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0514 | 0.1498 | 9.1435 | 0.0015 | 0.0018 | 8.9362 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1837 | 0.3652 | 107.57 | 0.0444 | 0.0388 | 12.618 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0505 | 0.1249 | 3.2858 | 0.0003 | 0.0002 | 8.4601 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0616 | 0.1458 | 3.3525 | 0.0022 | 0.0018 | 8.5809 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0562 | 0.1358 | 3.4949 | 0.003 | 0.0023 | 9.0445 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0572 | 0.1418 | 3.7264 | 0.0024 | 0.0015 | 9.8165 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0777 | 0.1935 | 3.9898 | 0.005 | 0.0044 | 11.637 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1216 | 0.3892 | 5.5767 | 0.0055 | 0.0046 | 15.534 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1595 | 0.357 | 7.5221 | 0.0088 | 0.0055 | 20.336 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0423 | 0.1687 | 3.7126 | 0.0032 | 0.0022 | 5.6488 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0608 | 0.1779 | 6.4238 | 0.0201 | 0.0167 | 8.995 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0802 | 0.2008 | 20.048 | 0.0244 | 0.0213 | 11.321 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.103 | 0.1966 | 37.424 | 0.0876 | 0.0562 | 12.938 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2383 | 0.3306 | 43.406 | 0.0854 | 0.0709 | 18.075 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3458 | 1.7384 | 7.4371 | 0.0266 | 0.0196 | 9.4875 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1971 | 1.5439 | 3.8738 | 0.027 | 0.0213 | 9.4736 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7858 | 1.0041 | 3.1473 | 0.0147 | 0.0116 | 9.6076 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6302 | 0.8018 | 2.4367 | 0.0147 | 0.012 | 9.6749 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3078 | 0.418 | 1.5462 | 0.0025 | 0.0019 | 9.6647 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1596 | 0.2232 | 1.4562 | 0.0024 | 0.002 | 9.6558 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.076 | 0.1104 | 1.4575 | 0.0032 | 0.0024 | 9.6581 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0957 | 0.2246 | 16.362 | 0.0694 | 0.0451 | 11.436 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0847 | 0.211 | 17.052 | 0.0354 | 0.0255 | 11.646 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0786 | 0.1826 | 16.979 | 0.0369 | 0.0179 | 11.807 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1106 | 0.2235 | 17.713 | 0.0949 | 0.065 | 11.889 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0757 | 0.2382 | 17.796 | 0.0179 | 0.0104 | 11.955 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1335 | 0.8238 | 2.9844 | 0.1238 | 0.0822 | 14.264 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.071 | 0.5592 | 3.1381 | 0.093 | 0.0676 | 14.741 |
