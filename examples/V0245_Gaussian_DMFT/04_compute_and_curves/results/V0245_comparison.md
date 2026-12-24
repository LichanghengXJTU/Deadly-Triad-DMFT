# V0245 macro and micro comparison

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
| All conditions | 104 | 0.22615 (102) | 0.39045 (102) | 3.041 (102) | 0.0127 (102) | 0.0084 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.29935 (16) | 0.5456 (16) | 2.1807 (16) | 0.0261 (16) | 0.02015 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.3497 (20) | 0.5932 (20) | 2.6256 (20) | 0.02815 (20) | 0.0223 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.26775 (12) | 0.45705 (12) | 2.0922 (12) | 0.0366 (12) | 0.02555 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.16085 (14) | 0.27525 (14) | 5.8494 (14) | 0.00335 (14) | 0.002 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.18065 (14) | 0.2638 (14) | 5.2035 (14) | 0.00435 (14) | 0.0032 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.24365 (12) | 0.3762 (12) | 5.3884 (12) | 0.0071 (12) | 0.00585 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.27535 (14) | 0.6547 (14) | 2.4188 (14) | 0.0227 (14) | 0.0158 (14) |

## Paired measurements by condition

[Atlas](V0245_all_conditions_atlas.png) · [All observables and event times](V0245_grid_all_conditions_metrics.csv) · [Contrast panels](V0245_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1832 | 0.2639 | 6.0207 | 0.005 | 0.0041 | 45.706 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2284 | 0.346 | 6.3411 | 0.0055 | 0.0038 | 45.846 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1742 | 0.2604 | 3.7583 | 0.0041 | 0.0024 | 45.358 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1197 | 0.1839 | 2.4388 | 0.009 | 0.0052 | 43.536 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1964 | 0.3955 | 2.2109 | 0.0129 | 0.0104 | 43.265 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3122 | 0.5445 | 2.0959 | 0.012 | 0.0072 | 42.767 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1983 | 0.3602 | 2.4878 | 0.0199 | 0.0112 | 52.528 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2037 | 0.3744 | 2.1506 | 0.052 | 0.0368 | 49.11 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4087 | 0.9903 | 2.4633 | 0.0599 | 0.0573 | 63.424 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2865 | 0.5467 | 1.7778 | 0.0421 | 0.0347 | 63.505 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3423 | 0.5488 | 1.2435 | 0.0712 | 0.0376 | 59.958 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6132 | 0.7851 | 1.9537 | 0.1118 | 0.0905 | 55.493 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3628 | 0.7142 | 1.9736 | 0.0287 | 0.0199 | 64.833 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3562 | 0.7642 | 1.8848 | 0.0235 | 0.0204 | 65.054 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3298 | 1.3002 | 1.8227 | 0.0656 | 0.0573 | 60.984 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3192 | 1.3267 | 2.6368 | 0.0451 | 0.0327 | 57.352 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2178 | 0.2302 | 5.2618 | 0.0074 | 0.0063 | 80.55 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3104 | 0.3524 | 1.91 | 0.0104 | 0.0074 | 117.88 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3592 | 0.5277 | 1.948 | 0.0285 | 0.0265 | 130.67 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4172 | 0.6131 | 1.9004 | 0.0613 | 0.0593 | 95.428 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2251 | 0.2453 | 4.7872 | 0.0078 | 0.0064 | 76.927 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3799 | 0.4875 | 1.9484 | 0.0392 | 0.0337 | 104.68 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4334 | 0.8391 | 2.0131 | 0.0381 | 0.0324 | 106.99 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4654 | 0.7432 | 2.5177 | 0.0219 | 0.0167 | 76.718 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1504 | 0.2563 | 6.2558 | 0.0026 | 0.0014 | 34.034 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2773 | 0.5408 | 1.9218 | 0.0132 | 0.005 | 33.389 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4256 | 0.9731 | 2.6075 | 0.0316 | 0.024 | 64.06 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5835 | 1.397 | 2.0802 | 0.0445 | 0.0448 | 65.321 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1575 | 0.267 | 4.6718 | 0.0049 | 0.0031 | 34.103 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1993 | 0.5304 | 2.6437 | 0.0278 | 0.0097 | 32.686 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5573 | 2.3282 | 3.891 | 0.0241 | 0.0177 | 61.117 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3836 | 1.6851 | 2.48 | 0.0225 | 0.0206 | 63.133 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.2984 | 0.5755 | 27.459 | 0.2279 | 0.2311 | 53.19 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.1535 | 0.6109 | 5.0431 | 0.6219 | 0.5731 | 38.061 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.3402 | 0.9262 | 3.4383 | 2.6109 | 2.4989 | 35.301 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.4897 | 1.4747 | 3.8064 | 2.1742 | 2.1497 | 41.347 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2684 | 0.476 | 2.1194 | 0.0265 | 0.0169 | 33.07 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1672 | 0.3563 | 2.3059 | 0.0095 | 0.0038 | 33.043 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3383 | 0.5061 | 2.0651 | 0.0438 | 0.0228 | 37.7 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2145 | 0.4381 | 1.3682 | 0.0552 | 0.0487 | 35.001 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2676 | 0.4381 | 2.4382 | 0.0248 | 0.0113 | 33.1 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2252 | 0.3659 | 2.5294 | 0.0477 | 0.0391 | 32.771 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2688 | 0.4988 | 1.7179 | 0.0364 | 0.0264 | 37.39 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3128 | 0.7962 | 2.1791 | 0.0368 | 0.0304 | 34.645 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1909 | 0.3597 | 1.9237 | 0.0354 | 0.0247 | 32.229 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2679 | 0.5426 | 2.1364 | 0.0178 | 0.0113 | 32.514 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.27 | 0.5471 | 1.5883 | 0.0935 | 0.0536 | 37.271 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.127 | 0.1919 | 1.3355 | 0.0908 | 0.0552 | 35.637 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1714 | 0.283 | 7.7423 | 0.0018 | 0.0008 | 34.145 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1694 | 0.2825 | 7.0032 | 0.0026 | 0.0017 | 34.106 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1731 | 0.3085 | 6.2747 | 0.002 | 0.0011 | 34.144 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1573 | 0.2528 | 6.083 | 0.0086 | 0.0066 | 34.184 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1573 | 0.2812 | 5.6158 | 0.0058 | 0.0039 | 34.005 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1572 | 0.2673 | 5.5533 | 0.0105 | 0.0081 | 34.105 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1594 | 0.257 | 4.9042 | 0.008 | 0.0063 | 34.08 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1638 | 0.2633 | 4.4839 | 0.0078 | 0.0058 | 34.049 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1913 | 0.4002 | 9.9098 | 0.0046 | 0.0034 | 58.064 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1658 | 0.3419 | 8.3623 | 0.0039 | 0.0023 | 48.74 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1623 | 0.311 | 6.5152 | 0.0028 | 0.0017 | 39.347 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.157 | 0.2693 | 4.8117 | 0.0017 | 0.0008 | 32.32 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1533 | 0.2309 | 4.36 | 0.0023 | 0.0015 | 22.63 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.1253 | 0.1888 | 4.0582 | 0.0016 | 0.0006 | 19.304 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.2495 | 0.2495 | 5.1532 | 0.0032 | 0.0027 | 90.059 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.2119 | 0.2486 | 5.3182 | 0.0027 | 0.0017 | 68.12 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1947 | 0.2895 | 5.2623 | 0.0079 | 0.0058 | 45.554 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1509 | 0.2629 | 5.4746 | 0.0057 | 0.0035 | 29.264 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1582 | 0.3172 | 5.1311 | 0.0055 | 0.0038 | 21.318 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1526 | 0.3489 | 5.4394 | 0.0026 | 0.0017 | 17.84 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1267 | 0.2629 | 5.3077 | 0.0072 | 0.0059 | 17.963 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2044 | 0.2817 | 4.9583 | 0.0059 | 0.0023 | 56.798 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1937 | 0.2598 | 5.0517 | 0.0125 | 0.009 | 51.448 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1697 | 0.2407 | 5.1754 | 0.0024 | 0.0014 | 47.705 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1719 | 0.2482 | 5.127 | 0.0031 | 0.0029 | 44.59 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2271 | 0.3456 | 4.9483 | 0.0029 | 0.0029 | 42.506 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1787 | 0.2647 | 5.2316 | 0.003 | 0.0035 | 40.466 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1826 | 0.2686 | 23.174 | 0.0756 | 0.0661 | 38.38 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1634 | 0.2403 | 6.1444 | 0.0003 | 0.0003 | 43.245 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1695 | 0.2481 | 5.9408 | 0.0022 | 0.0018 | 43.536 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1954 | 0.279 | 5.5363 | 0.003 | 0.002 | 43.995 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.18 | 0.2658 | 5.2406 | 0.0074 | 0.0055 | 45.723 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2404 | 0.367 | 5.8632 | 0.0049 | 0.0031 | 50.789 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2469 | 0.3417 | 7.7337 | 0.0085 | 0.0062 | 68.377 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4031 | 0.5825 | 9.3852 | 0.012 | 0.0075 | 96.544 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2073 | 0.4987 | 2.3682 | 0.0036 | 0.0027 | 32.019 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2552 | 0.3854 | 1.7256 | 0.0068 | 0.0063 | 32.295 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3344 | 0.4722 | 1.731 | 0.0131 | 0.0087 | 45.571 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3187 | 0.4619 | 2.4717 | 0.1349 | 0.0863 | 81.222 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5049 | 0.6106 | 2.4319 | 0.2394 | 0.1163 | 114.55 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.6002 | 1.7983 | 19.132 | 0.0326 | 0.0234 | 46.238 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.4178 | 1.5848 | 9.2666 | 0.0325 | 0.0257 | 45.318 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9411 | 1.057 | 5.9893 | 0.0195 | 0.0152 | 45.989 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7449 | 0.8296 | 3.9058 | 0.0185 | 0.015 | 45.48 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3637 | 0.4107 | 2.4719 | 0.0041 | 0.0026 | 45.696 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.188 | 0.2095 | 1.8977 | 0.0039 | 0.0026 | 45.661 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1199 | 0.1424 | 1.7409 | 0.0057 | 0.0046 | 45.795 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2159 | 0.458 | 2.2344 | 0.0122 | 0.0081 | 34.785 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2624 | 0.5895 | 2.2101 | 0.0259 | 0.0164 | 35.723 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2646 | 0.6314 | 2.5844 | 0.0189 | 0.0132 | 35.637 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2516 | 0.506 | 1.8092 | 0.0675 | 0.0409 | 35.768 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2861 | 0.678 | 2.4537 | 0.037 | 0.023 | 35.118 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.6296 | 1.2347 | 2.3839 | 0.0764 | 0.0631 | 59.282 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2597 | 0.7234 | 1.2245 | 0.0804 | 0.044 | 59.843 |
