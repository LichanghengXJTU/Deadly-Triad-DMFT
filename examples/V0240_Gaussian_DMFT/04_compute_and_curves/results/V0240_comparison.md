# V0240 macro and micro comparison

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
| All conditions | 104 | 0.2203 (102) | 0.3842 (102) | 3.3604 (102) | 0.0117 (102) | 0.0075 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.2829 (16) | 0.5216 (16) | 2.1339 (16) | 0.02595 (16) | 0.01995 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.3559 (20) | 0.59765 (20) | 2.7346 (20) | 0.0269 (20) | 0.01995 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.24955 (12) | 0.467 (12) | 2.2821 (12) | 0.03495 (12) | 0.02415 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.15455 (14) | 0.2779 (14) | 6.0581 (14) | 0.00365 (14) | 0.00285 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.17615 (14) | 0.26395 (14) | 5.5557 (14) | 0.0036 (14) | 0.00295 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.2226 (12) | 0.34415 (12) | 5.7607 (12) | 0.00685 (12) | 0.005 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.2663 (14) | 0.5858 (14) | 2.4172 (14) | 0.0211 (14) | 0.0148 (14) |

## Paired measurements by condition

[Atlas](V0240_all_conditions_atlas.png) · [All observables and event times](V0240_grid_all_conditions_metrics.csv) · [Contrast panels](V0240_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1802 | 0.2564 | 6.1605 | 0.004 | 0.0034 | 43.757 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2167 | 0.3267 | 6.5118 | 0.0043 | 0.0029 | 43.888 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1756 | 0.2631 | 3.7304 | 0.0036 | 0.0021 | 43.765 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1326 | 0.2154 | 2.1673 | 0.0089 | 0.0052 | 42.127 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2058 | 0.4477 | 2.2688 | 0.0126 | 0.0102 | 41.47 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2823 | 0.4847 | 1.9829 | 0.0107 | 0.0064 | 41.219 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1939 | 0.333 | 2.606 | 0.0215 | 0.0115 | 50.824 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1923 | 0.3683 | 2.1005 | 0.0496 | 0.0357 | 47.609 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3979 | 0.9839 | 2.445 | 0.0589 | 0.0565 | 64.048 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2835 | 0.5585 | 1.8142 | 0.042 | 0.0346 | 64.1 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3463 | 0.5617 | 1.2784 | 0.0703 | 0.0366 | 60.544 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6061 | 0.8024 | 2.0177 | 0.1142 | 0.0923 | 55.783 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3779 | 0.6787 | 1.9133 | 0.0283 | 0.0195 | 63.527 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3574 | 0.7701 | 1.8778 | 0.0236 | 0.0204 | 63.78 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3392 | 1.2731 | 1.7527 | 0.0662 | 0.0578 | 59.875 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3352 | 1.3093 | 2.5903 | 0.0441 | 0.0319 | 56.65 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2176 | 0.2302 | 5.7092 | 0.0056 | 0.0047 | 77.49 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3014 | 0.3421 | 2.2071 | 0.01 | 0.0074 | 114.18 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3525 | 0.549 | 2.0027 | 0.0286 | 0.0267 | 113.42 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4246 | 0.6052 | 1.8728 | 0.0621 | 0.06 | 114.11 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2118 | 0.2312 | 5.4772 | 0.0084 | 0.007 | 73.771 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.399 | 0.5165 | 1.9288 | 0.0375 | 0.0323 | 101.09 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4082 | 0.85 | 2.0079 | 0.0371 | 0.0315 | 91.736 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4724 | 0.7211 | 2.4999 | 0.0221 | 0.0168 | 92.779 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1465 | 0.2529 | 6.358 | 0.0025 | 0.0014 | 32.586 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2619 | 0.5181 | 2.3774 | 0.0144 | 0.0056 | 32.686 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4201 | 0.9875 | 2.6625 | 0.0308 | 0.0232 | 64.728 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5955 | 1.3872 | 1.9989 | 0.0436 | 0.0442 | 63.885 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.147 | 0.2564 | 5.2027 | 0.0041 | 0.0025 | 32.696 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2192 | 0.6183 | 2.8066 | 0.0252 | 0.0093 | 31.668 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5329 | 2.3532 | 3.9629 | 0.0241 | 0.0178 | 61.852 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3918 | 1.6895 | 2.4406 | 0.0231 | 0.0207 | 61.799 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.1719 | 0.4403 | 6.3789 | 0.0307 | 0.0192 | 53.041 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.1473 | 0.5901 | 4.3403 | 0.3158 | 0.2206 | 37.066 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.3593 | 0.9808 | 3.654 | 2.1661 | 2.1612 | 37.389 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.4858 | 1.4055 | 3.7803 | 2.7307 | 2.5735 | 37.573 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2515 | 0.4503 | 2.3077 | 0.0294 | 0.019 | 32.375 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1619 | 0.3311 | 2.4196 | 0.0091 | 0.0038 | 32.299 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.306 | 0.4837 | 2.1741 | 0.0445 | 0.0237 | 37.207 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2288 | 0.5335 | 1.6045 | 0.0533 | 0.0478 | 34.828 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2871 | 0.4354 | 2.4904 | 0.0226 | 0.0096 | 32.3 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2305 | 0.3747 | 2.5585 | 0.0479 | 0.0396 | 32.071 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2716 | 0.5608 | 2.2801 | 0.034 | 0.0241 | 36.903 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3185 | 0.726 | 2.2842 | 0.0352 | 0.0294 | 34.569 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1862 | 0.3554 | 2.2697 | 0.0347 | 0.0242 | 31.316 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2626 | 0.5886 | 2.4465 | 0.0186 | 0.0116 | 31.656 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2476 | 0.5203 | 1.8308 | 0.0904 | 0.0514 | 36.541 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1334 | 0.2011 | 1.3845 | 0.0932 | 0.0595 | 35.428 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1692 | 0.2838 | 7.7775 | 0.0019 | 0.0011 | 32.677 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1739 | 0.3003 | 7.0264 | 0.0035 | 0.0024 | 32.673 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1667 | 0.2976 | 6.4704 | 0.002 | 0.001 | 32.792 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1521 | 0.2511 | 6.2323 | 0.0074 | 0.0055 | 32.781 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1541 | 0.2774 | 5.8839 | 0.0054 | 0.0038 | 32.617 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.147 | 0.2541 | 5.746 | 0.0088 | 0.0067 | 32.688 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1493 | 0.242 | 5.4836 | 0.0079 | 0.0064 | 32.688 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1708 | 0.2784 | 5.2134 | 0.0049 | 0.0039 | 32.691 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1806 | 0.3937 | 10.201 | 0.0038 | 0.004 | 57.293 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1556 | 0.3328 | 9.0165 | 0.0041 | 0.0033 | 47.33 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.155 | 0.3114 | 6.9195 | 0.0025 | 0.0018 | 37.784 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1425 | 0.244 | 5.191 | 0.0021 | 0.0013 | 30.798 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1456 | 0.2249 | 4.6326 | 0.0024 | 0.0016 | 21.573 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.1186 | 0.1795 | 4.3625 | 0.0016 | 0.0006 | 18.746 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.2457 | 0.2457 | 5.5533 | 0.0032 | 0.0028 | 86.593 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.2082 | 0.2461 | 5.7027 | 0.002 | 0.0009 | 65.511 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1907 | 0.2827 | 5.5582 | 0.0068 | 0.0053 | 43.643 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1462 | 0.2638 | 5.6969 | 0.0037 | 0.0024 | 28.005 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1489 | 0.3103 | 5.4755 | 0.0053 | 0.0039 | 20.427 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1361 | 0.3073 | 5.6029 | 0.0035 | 0.0026 | 17.438 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1207 | 0.2653 | 5.6866 | 0.0039 | 0.0033 | 17.665 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2041 | 0.2844 | 5.3059 | 0.0051 | 0.002 | 54.794 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1787 | 0.2391 | 5.2923 | 0.0108 | 0.0076 | 49.317 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1769 | 0.2604 | 5.4223 | 0.0022 | 0.0012 | 45.637 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1619 | 0.235 | 5.4049 | 0.0033 | 0.0031 | 42.543 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2331 | 0.3668 | 5.4582 | 0.0027 | 0.0027 | 40.694 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1675 | 0.2558 | 5.6147 | 0.0029 | 0.0034 | 38.512 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1754 | 0.2641 | 16.504 | 0.0413 | 0.0347 | 36.586 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1555 | 0.2283 | 6.6342 | 0.0003 | 0.0003 | 41.288 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1566 | 0.2308 | 6.3694 | 0.0028 | 0.0022 | 41.429 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1902 | 0.2774 | 5.9114 | 0.0028 | 0.002 | 41.961 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1751 | 0.2634 | 5.61 | 0.0064 | 0.0048 | 43.766 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2214 | 0.3335 | 6.0651 | 0.0038 | 0.0025 | 49.266 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2372 | 0.335 | 7.9958 | 0.0076 | 0.006 | 67.395 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3881 | 0.5726 | 9.5593 | 0.0079 | 0.0052 | 96.19 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1934 | 0.4433 | 2.2931 | 0.0037 | 0.0028 | 31.128 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2238 | 0.3533 | 1.9699 | 0.0073 | 0.0068 | 31.413 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2919 | 0.428 | 1.8745 | 0.0128 | 0.0084 | 43.8 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3154 | 0.4448 | 2.4442 | 0.133 | 0.0841 | 78.413 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4563 | 0.5452 | 2.6461 | 0.2608 | 0.1396 | 110.83 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5647 | 1.7564 | 20.768 | 0.0337 | 0.0246 | 44.113 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3733 | 1.5352 | 9.871 | 0.0312 | 0.0246 | 43.262 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9063 | 1.0173 | 6.4782 | 0.0177 | 0.0139 | 43.949 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7222 | 0.8046 | 4.0068 | 0.0184 | 0.0149 | 43.777 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3563 | 0.4018 | 2.1946 | 0.0057 | 0.0044 | 43.701 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1839 | 0.2047 | 2.0412 | 0.0031 | 0.0021 | 43.783 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1104 | 0.1316 | 1.7264 | 0.0067 | 0.0053 | 43.711 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2028 | 0.4159 | 2.3888 | 0.0084 | 0.0042 | 33.586 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2541 | 0.523 | 2.0515 | 0.0216 | 0.0138 | 34.478 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.261 | 0.5644 | 3.0668 | 0.0206 | 0.0147 | 34.346 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2609 | 0.4982 | 1.8393 | 0.0722 | 0.0439 | 34.326 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2716 | 0.6072 | 2.6097 | 0.0369 | 0.0228 | 33.825 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.6274 | 1.2355 | 2.4456 | 0.0742 | 0.0613 | 59.693 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2486 | 0.7172 | 1.2058 | 0.0774 | 0.0429 | 60.382 |
