# V0238 macro and micro comparison

NGQ-DMFT uses Q = 25600 particles. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2. Each particle carries its own state into the next batch. Trace norm averages the absolute trace. Dynamic M2 uses the first action of the next batch. Crossing one describes a single multiplier. A product over dependent steps requires its joint law.

Of 104 conditions, 100 have a paired checkpoint and 4 have none. The count with exactly one checkpoint is 44. Numerical failures affected 0 conditions.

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
| All conditions | 104 | 0.14205 (100) | 0.9398 (100) | 4.5301 (100) | 0.00865 (100) | 0.00455 (100) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.4449 (16) | 1.0059 (16) | 2.0568 (16) | 0.03025 (16) | 0.0254 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.1714 (20) | 1.3959 (20) | 3.9397 (20) | 0.01095 (20) | 0.0072 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.1116 (12) | 1.052 (12) | 2.3864 (12) | 0.0019 (12) | 0 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.10055 (14) | 0.86775 (14) | 6.0958 (14) | 0.00335 (14) | 0.0006 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.12065 (12) | 0.6564 (12) | 6.5172 (12) | 0.0034 (12) | 0.0019 (12) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.1451 (12) | 0.89025 (12) | 5.7553 (12) | 0.0055 (12) | 0.00275 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.1105 (14) | 1.1964 (14) | 3.1742 (14) | 0.0104 (14) | 0.00385 (14) |

## Paired measurements by condition

[Atlas](V0238_all_conditions_atlas.png) · [All observables and event times](V0238_grid_all_conditions_metrics.csv) · [Contrast panels](V0238_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1403 | 0.3152 | 7.3553 | 0.0081 | 0.0069 | 18.82 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1422 | 0.3145 | 11.715 | 0.0066 | 0.0052 | 18.92 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1036 | 0.2792 | 4.1772 | 0.0061 | 0.0049 | 18.106 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0793 | 0.2162 | 69.771 | 0.0095 | 0.0085 | 14.912 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4106 | 0.6266 | 1.7445 | 0.0155 | 0.0071 | 60.882 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6201 | 0.9987 | 3.046 | 0.0242 | 0.0181 | 61.441 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5727 | 1.0076 | 1.5449 | 0.0206 | 0.0125 | 77.011 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7712 | 1.0043 | 1.7451 | 0.0267 | 0.014 | 81.332 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.277 | 0.8807 | 2.0322 | 0.0487 | 0.0389 | 81.177 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6626 | 1.7236 | 1.5561 | 0.0696 | 0.0578 | 80.85 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4075 | 1.111 | 1.6596 | 0.1131 | 0.0938 | 88.759 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5804 | 1.3182 | 1.4857 | 0.1569 | 0.1379 | 79.555 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5544 | 1.3169 | 2.0814 | 0.0338 | 0.0327 | 79.127 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.42 | 1.0671 | 3.1918 | 0.0572 | 0.0413 | 79.672 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6732 | 2.1983 | 2.734 | 0.11 | 0.1126 | 85.126 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4698 | 1.356 | 1.7328 | 0.101 | 0.0926 | 78.483 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.152 | 0.3634 | 6.466 | 0.0058 | 0.0048 | 18.302 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2548 | 0.5152 | 1.3751 | 0.0215 | 0.0141 | 63.69 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.0402 | 2.2356 | 3.7875 | 0.0171 | 0.0108 | 89.09 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4311 | 1.2711 | 2.7021 | 0.0425 | 0.037 | 89.469 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1661 | 0.4216 | 19.716 | 0.0163 | 0.0157 | 17.304 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3899 | 0.6164 | 3.2455 | 0.0153 | 0.0096 | 62.754 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.2348 | 2.5263 | 2.9113 | 0.0393 | 0.0307 | 88.699 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.5684 | 2.206 | 8.3279 | 0.0235 | 0.0181 | 94.723 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1467 | 0.2973 | 9.5353 | 0.0066 | 0.004 | 19.715 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5802 | 0.9415 | 1.9215 | 0.0373 | 0.0316 | 61.76 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4479 | 1.2938 | 3.7207 | 0.0724 | 0.0651 | 80.927 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4762 | 1.6808 | 2.3611 | 0.0372 | 0.0323 | 79.158 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0831 | 0.8129 | 5.3342 | 0.0001 | 0 | 8.634 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0437 | 0.8999 | 2.2395 | 0 | 0 | 7.4464 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1152 | 7.0202 | 6.4477 | 0.0004 | 0 | 5.2986 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0735 | 4.3594 | 3.4145 | 0.0006 | 0 | 5.3558 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.1767 | 1.498 | 4.8829 | 0 | 0 | 20.208 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.0889 | 1.6815 | 4.0918 | 0 | 0 | 13.96 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.1013 | 4.9956 | 6.2892 | 0.0002 | 0 | 11.128 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 22 | 1 | 1 | theoretical horizon | 0.0928 | 4.6705 | 6.3712 | 0.0002 | 0 | 11.131 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3253 | 0.5879 | 3.1005 | 0.0152 | 0.0086 | 63.823 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4943 | 0.7433 | 2.4102 | 0.0732 | 0.0593 | 63.095 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3964 | 0.7247 | 2.2826 | 0.0342 | 0.0193 | 79.058 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4493 | 0.7532 | 1.5097 | 0.0976 | 0.0806 | 84.19 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1177 | 2.4869 | 3.3297 | 0.0018 | 0 | 7.3959 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0932 | 1.8947 | 3.008 | 0.0009 | 0 | 7.5675 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1468 | 2.8406 | 3.4988 | 0.002 | 0 | 9.3037 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0268 | 0.551 | 0.9124 | 0.0076 | 0 | 8.6662 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0534 | 1.11 | 2.0968 | 0.0001 | 0 | 7.4043 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0484 | 0.9941 | 2.3627 | 0.0003 | 0 | 7.4198 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.1055 | 2.112 | 2.7667 | 0.0002 | 0 | 9.0687 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0737 | 1.4998 | 2.2562 | 0.0001 | 0 | 8.625 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2082 | 0.3718 | 9.231 | 0.0053 | 0.0043 | 18.61 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.138 | 0.2921 | 8.0073 | 0.0031 | 0.0018 | 19.067 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1523 | 0.3052 | 8.3074 | 0.0148 | 0.012 | 19.726 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 60 | 1 | 2 | macro half split | 0.0942 | 0.9196 | 5.4423 | 0.0024 | 0.0007 | 8.7391 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 50 | 1 | 2 | micro half split | 0.1069 | 1.0416 | 6.0388 | 0.0109 | 0.0005 | 8.7604 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 30 | 1 | 1 | macro half split | 0.1275 | 1.2409 | 5.267 | 0.0012 | 0 | 8.7102 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0874 | 0.8526 | 5.5874 | 0 | 0 | 8.6913 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 40 | 1 | 1 | theoretical horizon | 0.0869 | 0.8492 | 6.2455 | 0.0002 | 0 | 8.6693 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.1339 | 1.6413 | 4.9048 | 0.0096 | 0.0136 | 12.36 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 56 | 1 | 2 | theoretical horizon | 0.1435 | 1.7373 | 6.1541 | 0.009 | 0.0061 | 10.496 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 55 | 1 | 2 | theoretical horizon | 0.094 | 1.1445 | 5.6566 | 0.0046 | 0.002 | 8.5197 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0726 | 0.8829 | 5.516 | 0.0003 | 0.0001 | 6.9281 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0511 | 0.6207 | 6.1527 | 0.0036 | 0 | 4.9535 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 50 | 1 | 1 | theoretical horizon | 0.0492 | 0.596 | 6.3045 | 0.0016 | 0 | 3.7447 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.1481 | 0.3226 | 8.4283 | 0.0155 | 0.0124 | 19.556 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.1434 | 0.3 | 32.058 | 0.009 | 0.0093 | 19.824 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 960 | 4 | 20 | micro half split | 0.1993 | 0.4224 | 20.736 | 0.0156 | 0.0165 | 19.808 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 40 | 1 | 1 | theoretical horizon | 0.0899 | 0.9066 | 6.1821 | 0.0003 | 0 | 8.4009 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 20 | 1 | 1 | theoretical horizon | 0.1057 | 1.1124 | 6.9639 | 0.0011 | 0 | 8.326 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 10 | 1 | 1 | theoretical horizon | 0.0822 | 0.93 | 6.0105 | 0.0007 | 0 | 8.2051 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.0908 | 0.983 | 6.2333 | 0.0012 | 0 | 8.4977 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 30 | 1 | 1 | theoretical horizon | 0.1062 | 1.2162 | 5.791 | 0.0001 | 0 | 7.4941 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1447 | 0.2768 | 6.3099 | 0.0056 | 0.0038 | 18.655 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1351 | 0.3163 | 6.0645 | 0.0094 | 0.009 | 17.416 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1373 | 0.3024 | 6.7246 | 0.0111 | 0.0109 | 17.266 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 10 | 1 | 1 | theoretical horizon | 0.0623 | 0.8904 | 13.652 | 0 | 0 | 6.0681 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | theoretical horizon | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1419 | 0.2818 | 7.2495 | 0.0005 | 0.0003 | 17.675 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1483 | 0.336 | 6.894 | 0.0025 | 0.0016 | 17.806 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1303 | 0.3065 | 7.626 | 0.0065 | 0.0051 | 18.49 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 130 | 1 | 3 | micro half split | 0.0921 | 0.8994 | 5.4171 | 0.0036 | 0.0024 | 8.5221 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 50 | 1 | 2 | micro half split | 0.0803 | 0.7844 | 5.7008 | 0.0239 | 0.0008 | 8.6794 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 60 | 1 | 2 | micro half split | 0.0907 | 0.8811 | 5.9814 | 0.002 | 0.0007 | 9.0361 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 40 | 1 | 1 | micro half split | 0.1098 | 1.0671 | 5.8098 | 0.0025 | 0 | 9.8614 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3784 | 0.9381 | 2.0185 | 0.0045 | 0.0031 | 37.262 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5699 | 0.9706 | 1.7412 | 0.0201 | 0.017 | 51.448 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6889 | 0.9283 | 2.6415 | 0.0195 | 0.0153 | 65.135 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.419 | 0.5934 | 9.4143 | 0.0784 | 0.0398 | 70.306 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 650 | 3 | 14 | micro half split | 0.658 | 1.0674 | 3.2852 | 0.1565 | 0.1187 | 72.416 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.347 | 1.7714 | 18.146 | 0.0436 | 0.0318 | 18.477 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1957 | 1.5502 | 8.5208 | 0.0422 | 0.0332 | 18.433 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7916 | 1.0089 | 5.6119 | 0.0209 | 0.0159 | 18.841 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6319 | 0.8017 | 3.8722 | 0.01 | 0.0073 | 18.818 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3063 | 0.4009 | 2.2829 | 0.0073 | 0.006 | 18.81 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1633 | 0.2461 | 2.2606 | 0.0083 | 0.0064 | 18.88 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0906 | 0.1558 | 6.763 | 0.0059 | 0.0037 | 18.85 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.1277 | 2.6767 | 2.9101 | 0.0108 | 0.0004 | 7.3351 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0933 | 1.9074 | 2.2405 | 0.0039 | 0.0002 | 7.5705 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0676 | 1.3839 | 3.4382 | 0.0097 | 0.0001 | 7.5421 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0415 | 0.8498 | 2.0533 | 0.0165 | 0.0007 | 7.4988 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.047 | 0.9571 | 2.3159 | 0.0056 | 0.0006 | 7.511 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.074 | 3.4418 | 3.7132 | 0.0369 | 0.0026 | 6.3567 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 50 | 1 | 2 | theoretical horizon | 0.0684 | 3.0878 | 2.8297 | 0.0189 | 0.004 | 6.5421 |
