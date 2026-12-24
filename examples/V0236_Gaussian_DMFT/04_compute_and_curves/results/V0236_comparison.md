# V0236 macro and micro comparison

Gaussian DMFT integrates observables over the predicted field law. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2.

Of 104 conditions, 101 have a paired checkpoint and 3 have none. The count with exactly one checkpoint is 3. Numerical failures affected 0 conditions.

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
| All conditions | 104 | 0.283 (101) | 0.5452 (101) | 3.4724 (101) | 0.0637 (101) | 0.0399 (101) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.3467 (16) | 0.94265 (16) | 2.2613 (16) | 0.11385 (16) | 0.0829 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.3017 (20) | 1.2175 (20) | 3.551 (20) | 0.1011 (20) | 0.07025 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.38165 (12) | 0.772 (12) | 2.1795 (12) | 0.44475 (12) | 0.30025 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.12675 (14) | 0.28465 (14) | 5.4435 (14) | 0.03025 (14) | 0.02105 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.1211 (13) | 0.3057 (13) | 5.2065 (13) | 0.0409 (13) | 0.0265 (13) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.16705 (12) | 0.40355 (12) | 5.2473 (12) | 0.0577 (12) | 0.035 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.3796 (14) | 0.7679 (14) | 2.2733 (14) | 0.1817 (14) | 0.13805 (14) |

## Paired measurements by condition

[Atlas](V0236_all_conditions_atlas.png) · [All observables and event times](V0236_grid_all_conditions_metrics.csv) · [Contrast panels](V0236_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1194 | 0.2631 | 6.3046 | 0.0551 | 0.0392 | 18.611 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1125 | 0.2798 | 6.1127 | 0.0552 | 0.0396 | 18.69 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0862 | 0.2336 | 3.4724 | 0.0203 | 0.0172 | 17.777 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0667 | 0.191 | 2.7651 | 0.0327 | 0.0195 | 14.255 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3134 | 0.5566 | 2.0935 | 0.1589 | 0.1258 | 61.029 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5488 | 0.913 | 2.5673 | 0.1322 | 0.0964 | 61.622 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5103 | 0.9383 | 1.8171 | 0.6216 | 0.4572 | 77.117 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6201 | 0.8456 | 1.6577 | 1.091 | 0.8046 | 81.384 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3433 | 0.947 | 1.8963 | 0.2698 | 0.173 | 80.876 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5327 | 1.7174 | 1.8078 | 0.1524 | 0.1061 | 81.31 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3501 | 1.0004 | 1.9993 | 0.4296 | 0.3347 | 87.891 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5525 | 1.3404 | 3.2404 | 1.3941 | 1.0227 | 79.352 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3309 | 0.9669 | 2.4291 | 0.0457 | 0.0259 | 78.928 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4529 | 1.1274 | 1.7137 | 0.0955 | 0.0694 | 79.442 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6314 | 2.0753 | 3.1347 | 0.0517 | 0.037 | 84.686 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.315 | 1.1487 | 1.9853 | 0.0349 | 0.0225 | 79 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1214 | 0.3082 | 5.4835 | 0.0531 | 0.0422 | 18.385 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2895 | 0.574 | 1.7806 | 0.0502 | 0.0377 | 63.872 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2557 | 0.8693 | 4.2233 | 0.0637 | 0.0525 | 88.979 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.5296 | 1.4936 | 2.974 | 0.0121 | 0.0107 | 89.407 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1173 | 0.3299 | 4.9005 | 0.0282 | 0.0216 | 17.956 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3139 | 0.5452 | 2.2071 | 0.1885 | 0.1472 | 62.857 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.1715 | 2.5163 | 2.8071 | 0.1052 | 0.0732 | 88.916 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.6977 | 2.4559 | 2.0878 | 0.0208 | 0.0187 | 88.181 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.122 | 0.2758 | 6.1273 | 0.018 | 0.0113 | 19 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5767 | 0.9414 | 2.4172 | 0.4188 | 0.3044 | 61.899 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.283 | 0.88 | 2.7552 | 0.097 | 0.0673 | 80.437 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5098 | 1.5897 | 1.8442 | 0.1286 | 0.0888 | 79.584 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1133 | 0.2616 | 4.4451 | 0.2052 | 0.132 | 19.578 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3369 | 0.5306 | 2.2106 | 0.1775 | 0.1028 | 67.55 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7528 | 2.4518 | 4.128 | 0.1989 | 0.1327 | 98.906 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6277 | 1.7764 | 1.5454 | 0.0217 | 0.0123 | 96.094 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 180 | 1 | 4 | micro half split | 0.1858 | 1.5636 | 4.6921 | 3.233 | 1.7913 | 23.233 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 32 | 1 | 1 | micro half split | 0.1295 | 2.4498 | 6.1605 | 0.0349 | 0 | 16.456 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 132 | 1 | 3 | gaussian pole | 0.1016 | 5.0083 | 6.7505 | 0.8429 | 1.2051 | 13.115 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 426 | 2 | 9 | micro half split | 3.183 | 5.8125 | 19.632 | 2.5861 | 2.2557 | 235.49 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3383 | 0.5912 | 2.4227 | 0.2856 | 0.1925 | 62.804 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3169 | 0.5228 | 2.1985 | 0.023 | 0.0122 | 63.125 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.481 | 0.8145 | 1.9641 | 0.6238 | 0.4443 | 79.096 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2956 | 0.5964 | 1.5738 | 3.0159 | 2.1859 | 84.037 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3257 | 0.8952 | 2.0909 | 0.0708 | 0.0471 | 64.129 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4001 | 0.7782 | 2.5148 | 0.4465 | 0.3083 | 63.899 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4904 | 0.9722 | 2.1982 | 0.1978 | 0.0992 | 80.796 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5521 | 0.7658 | 2.0362 | 1.7109 | 1.3299 | 85.971 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3632 | 0.5919 | 2.2881 | 0.3941 | 0.2595 | 67.412 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5661 | 0.7847 | 1.8957 | 0.443 | 0.2922 | 67.153 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7998 | 1.2269 | 2.8828 | 0.6223 | 0.4287 | 86.786 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2975 | 0.5431 | 2.1609 | 1.6925 | 1.1207 | 92.747 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1705 | 0.3393 | 7.6786 | 0.0268 | 0.0175 | 18.453 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.116 | 0.266 | 6.8194 | 0.0085 | 0.0056 | 18.762 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.113 | 0.2373 | 6.0259 | 0.0312 | 0.0218 | 19.037 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1141 | 0.2674 | 5.7694 | 0.0334 | 0.0224 | 19.118 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1263 | 0.2847 | 5.5126 | 0.0331 | 0.0212 | 19.165 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1371 | 0.419 | 5.3744 | 0.0149 | 0.0092 | 19.249 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1272 | 0.2799 | 4.4535 | 0.0293 | 0.0209 | 19.473 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1257 | 0.2895 | 4.3893 | 0.023 | 0.0144 | 19.703 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1735 | 0.4837 | 13.82 | 0.3659 | 0.2703 | 21.308 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1337 | 0.4689 | 6.0951 | 0.0369 | 0.0253 | 20.754 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1313 | 0.3247 | 4.9384 | 0.0373 | 0.0271 | 20.103 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.132 | 0.2846 | 5.2033 | 0.0667 | 0.0474 | 18.572 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1059 | 0.2231 | 4.6023 | 0.0034 | 0.0015 | 13.219 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0717 | 0.1893 | 4.4597 | 0.0038 | 0.0015 | 9.3814 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.128 | 0.3057 | 5.2449 | 0.0278 | 0.0172 | 18.973 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.153 | 0.3341 | 5.0698 | 0.0262 | 0.0179 | 18.983 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1658 | 0.3415 | 5.2326 | 0.0244 | 0.0162 | 18.964 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.114 | 0.2651 | 5.1858 | 0.0786 | 0.056 | 19.038 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1816 | 0.3817 | 5.3744 | 0.0409 | 0.0265 | 19.189 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1211 | 0.2786 | 4.9652 | 0.0434 | 0.0306 | 19.489 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1206 | 0.3504 | 4.675 | 0.0147 | 0.0109 | 20.022 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1566 | 0.3253 | 3.9638 | 0.0741 | 0.0399 | 21.618 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1316 | 0.3288 | 4.4453 | 0.0735 | 0.0458 | 19.58 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1136 | 0.235 | 5.2065 | 0.0499 | 0.0363 | 18.2 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1062 | 0.2625 | 5.2125 | 0.0432 | 0.0367 | 17.475 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1177 | 0.2645 | 5.4169 | 0.0176 | 0.016 | 17.058 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1084 | 0.2691 | 7.2495 | 0.0061 | 0.0063 | 17.254 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | micro half split | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.118 | 0.2372 | 6.1935 | 0.0006 | 0.0005 | 17.671 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1368 | 0.3209 | 5.8886 | 0.005 | 0.0038 | 17.77 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1154 | 0.303 | 5.3028 | 0.027 | 0.0195 | 18.214 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1336 | 0.2735 | 5.1918 | 0.0167 | 0.0125 | 18.912 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1242 | 0.278 | 5.5086 | 0.0483 | 0.0328 | 20.401 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1497 | 0.3736 | 7.0245 | 0.0671 | 0.0372 | 23.526 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1844 | 0.4335 | 7.9506 | 0.2006 | 0.0699 | 27.554 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.294 | 0.8579 | 1.7619 | 0.0185 | 0.0147 | 37.293 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.294 | 0.5981 | 1.6478 | 0.0948 | 0.0706 | 51.32 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4318 | 0.665 | 2.2252 | 0.4433 | 0.2993 | 65.179 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3966 | 0.5788 | 3.0177 | 1.113 | 0.7379 | 70.064 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8978 | 1.1494 | 3.319 | 2.7651 | 2.1028 | 71.66 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3394 | 1.7589 | 18.69 | 0.0326 | 0.0228 | 18.253 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.2004 | 1.5594 | 8.7726 | 0.0234 | 0.0183 | 18.189 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7963 | 1.0267 | 5.7122 | 0.0038 | 0.0025 | 18.604 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6281 | 0.7999 | 3.9144 | 0.0054 | 0.0024 | 18.623 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3088 | 0.4205 | 2.1871 | 0.0289 | 0.0213 | 18.575 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1631 | 0.25 | 1.6183 | 0.0236 | 0.0175 | 18.669 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.087 | 0.1766 | 2.1753 | 0.0689 | 0.0486 | 18.612 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4391 | 0.9544 | 2.3596 | 4.5027 | 3.3121 | 63.2 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.3088 | 0.7359 | 2.5797 | 3.8154 | 2.835 | 64.877 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2537 | 0.5194 | 2.0343 | 0.2945 | 0.2275 | 64.291 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4387 | 0.631 | 1.7182 | 2.67 | 1.896 | 65.394 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2003 | 0.4074 | 1.705 | 0.6557 | 0.4798 | 64.992 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4919 | 1.4345 | 2.4026 | 1.923 | 1.3764 | 98.429 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.3205 | 1.1756 | 1.2939 | 3.3774 | 2.4396 | 101.48 |
