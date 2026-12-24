# V0207 macro and micro comparison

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
| All conditions | 104 | 0.12605 (102) | 0.22065 (102) | 4.3286 (102) | 0.0199 (102) | 0.0118 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.1455 (16) | 0.26825 (16) | 3.0715 (16) | 0.03185 (16) | 0.01775 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.1881 (20) | 0.46215 (20) | 3.856 (20) | 0.02615 (20) | 0.0187 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.12575 (12) | 0.2188 (12) | 3.5298 (12) | 0.0539 (12) | 0.0361 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.09685 (14) | 0.16445 (14) | 5.3065 (14) | 0.0057 (14) | 0.00445 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.10005 (14) | 0.16135 (14) | 4.7759 (14) | 0.00305 (14) | 0.0022 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.10835 (12) | 0.2018 (12) | 4.8407 (12) | 0.0053 (12) | 0.0045 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.1631 (14) | 0.34295 (14) | 3.1282 (14) | 0.0268 (14) | 0.0184 (14) |

## Paired measurements by condition

[Atlas](V0207_all_conditions_atlas.png) · [All observables and event times](V0207_grid_all_conditions_metrics.csv) · [Contrast panels](V0207_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1095 | 0.1603 | 5.5929 | 0.002 | 0.0012 | 25.448 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1118 | 0.1656 | 5.7436 | 0.0013 | 0.0006 | 25.511 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0916 | 0.1334 | 3.9485 | 0.0061 | 0.0044 | 25.665 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0885 | 0.1345 | 2.4005 | 0.0069 | 0.0051 | 24.902 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1463 | 0.2422 | 3.2053 | 0.0329 | 0.0175 | 19.986 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1433 | 0.2394 | 3.3163 | 0.0236 | 0.0105 | 20.022 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1441 | 0.2489 | 2.4005 | 0.0308 | 0.0304 | 19.696 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1262 | 0.2397 | 2.4677 | 0.037 | 0.0094 | 18.26 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2322 | 0.5322 | 3.3873 | 0.0366 | 0.0253 | 34.522 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2417 | 0.4277 | 3.1142 | 0.0717 | 0.0616 | 34.54 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1619 | 0.2984 | 2.0903 | 0.0577 | 0.0446 | 26.759 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2346 | 0.4385 | 2.341 | 0.0889 | 0.0812 | 24.53 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1961 | 0.4295 | 3.1538 | 0.0223 | 0.0185 | 33.783 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.264 | 0.4311 | 3.0288 | 0.0359 | 0.0341 | 33.69 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1881 | 0.6409 | 1.5874 | 0.0353 | 0.018 | 25.985 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1447 | 0.2876 | 1.815 | 0.024 | 0.0166 | 24.559 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1198 | 0.1269 | 5.0392 | 0.0016 | 0.0013 | 43.169 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1687 | 0.194 | 3.3779 | 0.0328 | 0.0191 | 48.897 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2952 | 0.4605 | 2.5878 | 0.0556 | 0.0491 | 55.091 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2861 | 0.4804 | 3.1549 | 0.0191 | 0.0183 | 54.404 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1259 | 0.137 | 4.583 | 0.0043 | 0.0037 | 40.785 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1509 | 0.1738 | 9.0478 | 0.0368 | 0.032 | 44.333 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1947 | 0.345 | 2.6568 | 0.0269 | 0.0262 | 43.409 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2727 | 0.4747 | 2.489 | 0.0138 | 0.0104 | 42.535 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0961 | 0.1627 | 5.7128 | 0.0033 | 0.0024 | 19.692 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1232 | 0.2327 | 3.202 | 0.0357 | 0.0146 | 17.304 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2513 | 0.6164 | 3.0124 | 0.0528 | 0.0389 | 36.3 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2415 | 0.511 | 2.9885 | 0.0236 | 0.0197 | 34.751 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0959 | 0.1698 | 4.3341 | 0.0103 | 0.0076 | 19.659 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.117 | 0.2229 | 15.591 | 0.0232 | 0.0182 | 21.188 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1895 | 0.4749 | 2.4877 | 0.0254 | 0.0176 | 34.424 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1867 | 0.4638 | 2.7724 | 0.0209 | 0.0155 | 32.54 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.1719 | 0.4743 | 10.631 | 0.0444 | 0.0395 | 53.508 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 3.7642 | 4.223 | 43.422 | 3.0155 | 2.2893 | 64.279 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 4.4352 | 5.486 | 10.534 | 7.4717 | 6.7005 | 47.007 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 4.5484 | 5.4617 | 13.247 | 7.0217 | 6.1513 | 46.566 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1352 | 0.2708 | 3.9578 | 0.0276 | 0.0241 | 16.744 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1258 | 0.2545 | 3.2679 | 0.0352 | 0.018 | 16.729 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1267 | 0.2292 | 2.5176 | 0.0574 | 0.0294 | 15.319 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1184 | 0.199 | 2.2638 | 0.0546 | 0.0231 | 14.671 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1357 | 0.2515 | 3.3548 | 0.0404 | 0.028 | 16.192 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1101 | 0.2084 | 3.7049 | 0.0506 | 0.0349 | 16.234 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1014 | 0.1933 | 2.5941 | 0.0727 | 0.0398 | 15.334 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0682 | 0.1209 | 1.7739 | 0.0654 | 0.0412 | 14.301 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1049 | 0.2061 | 15.33 | 0.0523 | 0.0639 | 21.238 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1257 | 0.2346 | 15.855 | 0.0532 | 0.0373 | 21.273 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1683 | 0.263 | 13.693 | 0.0631 | 0.0523 | 20.719 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1294 | 0.1813 | 11.48 | 0.1116 | 0.0744 | 19.387 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.11 | 0.1778 | 7.4968 | 0.0046 | 0.0036 | 19.775 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1263 | 0.2313 | 6.4144 | 0.0047 | 0.0037 | 19.64 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0876 | 0.1491 | 5.6979 | 0.0016 | 0.0006 | 19.749 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0904 | 0.1543 | 5.3949 | 0.0069 | 0.0054 | 19.732 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1033 | 0.1716 | 5.2182 | 0.0071 | 0.0058 | 19.726 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0882 | 0.1521 | 4.9723 | 0.002 | 0.0016 | 19.675 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0997 | 0.175 | 4.7406 | 0.0078 | 0.0063 | 19.758 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.094 | 0.1462 | 4.3231 | 0.0071 | 0.0055 | 19.751 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1711 | 0.3663 | 10.038 | 0.0116 | 0.0095 | 57.445 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1632 | 0.3573 | 8.177 | 0.0035 | 0.0015 | 40.887 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1233 | 0.2573 | 5.597 | 0.0067 | 0.0055 | 25.722 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0931 | 0.1573 | 4.5703 | 0.0069 | 0.0052 | 18.123 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.074 | 0.1259 | 4.3704 | 0.0016 | 0.0009 | 11.47 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0749 | 0.1129 | 3.9441 | 0.0022 | 0.0013 | 9.5667 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.1322 | 0.1322 | 4.6272 | 0.0034 | 0.0024 | 49.443 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.1313 | 0.152 | 4.8736 | 0.0019 | 0.001 | 37.725 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1205 | 0.1725 | 4.8701 | 0.0018 | 0.001 | 25.544 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.0908 | 0.1743 | 4.7381 | 0.0033 | 0.0021 | 16.8 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.081 | 0.1691 | 4.7281 | 0.0033 | 0.0023 | 12.921 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.075 | 0.1625 | 4.8138 | 0.002 | 0.0015 | 10.75 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.0802 | 0.2187 | 4.4416 | 0.0023 | 0.0015 | 11.2 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1425 | 0.2064 | 4.678 | 0.006 | 0.0036 | 36.578 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1139 | 0.1611 | 4.8194 | 0.0072 | 0.0052 | 30.042 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1114 | 0.1586 | 4.5488 | 0.0034 | 0.0028 | 26.044 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0897 | 0.1301 | 4.9927 | 0.0013 | 0.0009 | 23.477 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0924 | 0.139 | 4.675 | 0.0028 | 0.0027 | 22.015 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0855 | 0.1354 | 4.963 | 0.0015 | 0.0018 | 20.638 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1077 | 0.1616 | 32.528 | 0.0438 | 0.0381 | 19.692 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0814 | 0.1204 | 5.0555 | 0.0003 | 0.0002 | 22.484 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0973 | 0.1416 | 4.9295 | 0.0022 | 0.0017 | 22.536 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0887 | 0.1315 | 4.752 | 0.003 | 0.0023 | 23.452 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0954 | 0.1409 | 5.1149 | 0.0023 | 0.0015 | 25.387 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1276 | 0.1874 | 5.7767 | 0.005 | 0.0044 | 31.62 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2415 | 0.3823 | 8.0024 | 0.0056 | 0.0046 | 49.615 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2572 | 0.3531 | 9.2811 | 0.0088 | 0.0056 | 75.085 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0846 | 0.2112 | 3.2391 | 0.003 | 0.0022 | 14.342 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0973 | 0.2107 | 4.0814 | 0.0207 | 0.017 | 14.398 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1194 | 0.2084 | 3.6637 | 0.0407 | 0.0309 | 21.391 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1479 | 0.1952 | 3.9337 | 0.1607 | 0.0913 | 37.737 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2337 | 0.2652 | 4.2414 | 0.2004 | 0.0967 | 51.304 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5539 | 1.7417 | 11.14 | 0.0267 | 0.0197 | 25.606 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3776 | 1.5422 | 5.6059 | 0.0269 | 0.0212 | 25.249 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9005 | 1.0028 | 4.06 | 0.0146 | 0.0116 | 25.43 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7195 | 0.8005 | 3.1328 | 0.0148 | 0.012 | 25.588 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3641 | 0.4194 | 1.8782 | 0.0024 | 0.0019 | 25.531 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1912 | 0.2226 | 1.689 | 0.0023 | 0.0019 | 25.48 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0926 | 0.1101 | 1.5749 | 0.0032 | 0.0024 | 25.485 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.133 | 0.2366 | 2.9458 | 0.0606 | 0.0513 | 18.384 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1179 | 0.2256 | 3.1237 | 0.0437 | 0.0257 | 18.454 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1081 | 0.1957 | 3.3873 | 0.0319 | 0.0171 | 18.168 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1118 | 0.2227 | 3.3436 | 0.0557 | 0.039 | 18.236 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.124 | 0.2665 | 3.6556 | 0.0177 | 0.0088 | 18.3 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2917 | 0.8411 | 2.0814 | 0.0616 | 0.039 | 26.702 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.135 | 0.4549 | 1.9523 | 0.0875 | 0.068 | 27.201 |
