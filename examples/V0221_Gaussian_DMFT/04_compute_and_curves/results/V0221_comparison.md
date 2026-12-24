# V0221 macro and micro comparison

Gaussian DMFT integrates observables over the predicted field law. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2.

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
| All conditions | 104 | 0.3729 (102) | 0.5529 (102) | 3.5852 (102) | 0.07025 (102) | 0.047 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.6159 (16) | 0.8774 (16) | 2.0375 (16) | 0.10905 (16) | 0.0793 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.6838 (20) | 0.9502 (20) | 3.3669 (20) | 0.11625 (20) | 0.08135 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.4693 (12) | 0.77145 (12) | 1.888 (12) | 0.4418 (12) | 0.2974 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.17955 (14) | 0.29475 (14) | 5.8306 (14) | 0.0337 (14) | 0.0221 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.19225 (14) | 0.30645 (14) | 5.0765 (14) | 0.0437 (14) | 0.0294 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.29275 (12) | 0.40725 (12) | 5.2528 (12) | 0.07485 (12) | 0.04195 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.5486 (14) | 0.81475 (14) | 2.2016 (14) | 0.1749 (14) | 0.1329 (14) |

## Paired measurements by condition

[Atlas](V0221_all_conditions_atlas.png) · [All observables and event times](V0221_grid_all_conditions_metrics.csv) · [Contrast panels](V0221_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1963 | 0.2768 | 6.2629 | 0.0585 | 0.0411 | 45.695 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.199 | 0.2929 | 6.1267 | 0.0594 | 0.0419 | 45.606 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1408 | 0.2109 | 3.2588 | 0.0195 | 0.017 | 45.654 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1215 | 0.1776 | 2.6728 | 0.0414 | 0.0243 | 43.922 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3544 | 0.5014 | 1.7184 | 0.1518 | 0.1205 | 77.418 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7122 | 0.9479 | 2.5369 | 0.123 | 0.0892 | 78.297 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5901 | 0.8636 | 1.8406 | 0.6292 | 0.4501 | 96.054 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.665 | 0.7663 | 2.1037 | 1.1011 | 0.8133 | 102.18 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6417 | 0.849 | 1.5515 | 0.2656 | 0.1703 | 195.75 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.0517 | 1.7026 | 1.876 | 0.1531 | 0.105 | 195.8 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6815 | 1.0473 | 1.9347 | 0.4498 | 0.3526 | 193.91 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9577 | 1.2042 | 2.9269 | 1.3824 | 1.0117 | 186 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5779 | 0.8912 | 1.9713 | 0.0437 | 0.0243 | 175 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7585 | 1.0634 | 1.4529 | 0.0951 | 0.0694 | 175.56 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.2351 | 2.0226 | 3.1681 | 0.0609 | 0.0438 | 175.56 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4997 | 0.9719 | 1.6604 | 0.0291 | 0.02 | 168.57 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3108 | 0.3293 | 5.1898 | 0.062 | 0.0482 | 81.133 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.5329 | 0.6238 | 1.8685 | 0.0383 | 0.0293 | 117.77 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.6025 | 0.8543 | 3.9304 | 0.0714 | 0.0591 | 186.34 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.9333 | 1.466 | 2.8312 | 0.0136 | 0.012 | 182.43 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.318 | 0.3471 | 4.2995 | 0.0287 | 0.0217 | 77.731 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.5548 | 0.6401 | 1.9639 | 0.1907 | 0.1482 | 105.81 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 2.0194 | 2.4717 | 2.6864 | 0.1126 | 0.0786 | 188.74 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.6622 | 2.4929 | 2.2294 | 0.02 | 0.0187 | 178.69 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1727 | 0.2742 | 6.1137 | 0.0178 | 0.011 | 34.118 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6932 | 1.0088 | 2.331 | 0.4044 | 0.2924 | 78.131 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6263 | 0.8105 | 2.2229 | 0.0895 | 0.0616 | 200.24 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.9376 | 1.7375 | 2.0192 | 0.1199 | 0.0841 | 170.03 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1665 | 0.2717 | 4.4584 | 0.2233 | 0.1386 | 34.044 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4157 | 0.5687 | 1.9778 | 0.1872 | 0.1082 | 80.18 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.1692 | 2.3467 | 3.9026 | 0.2191 | 0.1464 | 202.25 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.966 | 1.6995 | 1.4605 | 0.0246 | 0.0128 | 170.08 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.6744 | 0.8916 | 68.044 | 7.5433 | 4.961 | 52.849 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 791 | 4 | 16 | micro half split | 5.792 | 6.2381 | 27.744 | 8.1389 | 7.9183 | 81.141 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 653 | 3 | 14 | gaussian pole | 10.327 | 11.705 | 20.675 | 4.7543 | 4.8457 | 192.82 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 6.2141 | 7.1792 | 8.56 | 3.4721 | 3.2136 | 178.67 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3724 | 0.5506 | 1.7423 | 0.2749 | 0.1835 | 78.329 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3467 | 0.4962 | 1.8979 | 0.0147 | 0.0068 | 78.779 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5616 | 0.7744 | 1.8781 | 0.6635 | 0.4681 | 96.407 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3715 | 0.597 | 1.6247 | 3.0202 | 2.1825 | 102.49 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4011 | 0.7868 | 1.8331 | 0.0676 | 0.0444 | 79.127 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4732 | 0.7685 | 2.4362 | 0.4172 | 0.2872 | 78.768 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7133 | 1.1411 | 2.0976 | 0.258 | 0.1416 | 96.977 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7149 | 0.8153 | 2.4218 | 1.7565 | 1.3608 | 103.94 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4654 | 0.6556 | 2.2046 | 0.4099 | 0.269 | 79.853 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.8017 | 0.9484 | 1.6634 | 0.4664 | 0.3076 | 79.613 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.0312 | 1.4098 | 3.2678 | 0.6876 | 0.4772 | 100.44 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3898 | 0.5552 | 1.8218 | 1.8295 | 1.2308 | 105.84 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2247 | 0.3234 | 7.4223 | 0.0277 | 0.018 | 34.277 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1673 | 0.2623 | 6.703 | 0.0087 | 0.0056 | 34.263 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1552 | 0.2385 | 6.0723 | 0.0333 | 0.0228 | 34.14 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1753 | 0.2938 | 5.8979 | 0.0341 | 0.0224 | 34.017 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1768 | 0.2899 | 5.7633 | 0.0347 | 0.0218 | 34.307 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.237 | 0.445 | 5.4167 | 0.0162 | 0.0102 | 34.347 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.176 | 0.2795 | 4.7299 | 0.0358 | 0.0238 | 34.236 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1857 | 0.3033 | 4.6432 | 0.0195 | 0.0112 | 34.181 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.2271 | 0.4244 | 11.309 | 0.4518 | 0.3272 | 57.817 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.2398 | 0.4831 | 9.3689 | 0.0557 | 0.0399 | 49.218 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1823 | 0.3161 | 6.3524 | 0.0447 | 0.0314 | 39.619 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1931 | 0.2957 | 4.8574 | 0.0712 | 0.0501 | 32.243 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1531 | 0.2195 | 4.0326 | 0.0034 | 0.0016 | 22.826 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.1374 | 0.1921 | 3.9393 | 0.0037 | 0.0015 | 19.828 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.3137 | 0.3137 | 4.8914 | 0.0266 | 0.0161 | 90.399 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.2904 | 0.3373 | 5.0314 | 0.0253 | 0.0169 | 68.594 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2579 | 0.3652 | 5.1216 | 0.0257 | 0.0162 | 46.009 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1583 | 0.2667 | 5.2137 | 0.0878 | 0.0608 | 28.945 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1812 | 0.3407 | 5.2909 | 0.0406 | 0.025 | 21.197 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1463 | 0.2882 | 5.1961 | 0.0495 | 0.0338 | 20.821 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.129 | 0.3026 | 5.318 | 0.0119 | 0.0085 | 20.879 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2348 | 0.3103 | 4.9095 | 0.0693 | 0.0369 | 57.541 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2363 | 0.3296 | 4.9282 | 0.0799 | 0.0488 | 51.21 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1741 | 0.2319 | 4.9716 | 0.0501 | 0.0359 | 47.681 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1803 | 0.2537 | 4.8216 | 0.0468 | 0.0391 | 44.679 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2033 | 0.2873 | 5.0231 | 0.0192 | 0.0172 | 42.336 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1801 | 0.2659 | 5.7578 | 0.0078 | 0.0081 | 40.461 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2235 | 0.3172 | 30.176 | 0.1317 | 0.1135 | 38.817 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1761 | 0.24 | 6.3966 | 0.0005 | 0.0004 | 43.694 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2151 | 0.3046 | 5.7389 | 0.0047 | 0.0035 | 43.585 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2007 | 0.2954 | 5.2607 | 0.0309 | 0.022 | 44.183 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1832 | 0.2509 | 5.2449 | 0.016 | 0.0117 | 45.918 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2006 | 0.2804 | 5.7109 | 0.06 | 0.0381 | 51.52 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2616 | 0.374 | 7.3245 | 0.0897 | 0.0458 | 68.075 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3239 | 0.4405 | 8.4971 | 0.2313 | 0.0733 | 95.177 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5643 | 1.0525 | 2.0573 | 0.0185 | 0.0147 | 80.027 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4588 | 0.6498 | 1.4785 | 0.0935 | 0.0698 | 79.566 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5103 | 0.6518 | 1.588 | 0.4403 | 0.2952 | 78.971 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5189 | 0.618 | 2.0553 | 1.0534 | 0.69 | 81.738 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8486 | 0.9178 | 2.574 | 2.5758 | 1.9585 | 115.04 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.608 | 1.8243 | 20.691 | 0.0367 | 0.0252 | 46.213 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.4352 | 1.6149 | 10.014 | 0.0201 | 0.0162 | 45.145 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9526 | 1.0662 | 6.3711 | 0.004 | 0.0018 | 46.006 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7454 | 0.832 | 4.5679 | 0.0059 | 0.0026 | 45.76 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3734 | 0.4302 | 2.182 | 0.0317 | 0.0227 | 45.629 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2121 | 0.262 | 1.363 | 0.0244 | 0.0175 | 45.74 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1267 | 0.1674 | 2.2213 | 0.0742 | 0.0515 | 45.902 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.521 | 0.8657 | 1.8403 | 4.5076 | 3.3163 | 77.436 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4396 | 0.7975 | 2.5423 | 3.7863 | 2.809 | 78.46 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.289 | 0.4784 | 1.954 | 0.2756 | 0.2143 | 78.004 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.5762 | 0.7024 | 1.4128 | 2.6726 | 1.8951 | 79.512 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2295 | 0.3903 | 1.7019 | 0.6427 | 0.4707 | 79.203 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.9118 | 1.416 | 2.5826 | 1.9685 | 1.4067 | 195.35 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.5952 | 1.1958 | 1.2358 | 3.4765 | 2.5034 | 198.8 |
