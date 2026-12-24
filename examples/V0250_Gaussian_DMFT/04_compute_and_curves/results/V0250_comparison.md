# V0250 macro and micro comparison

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
| All conditions | 104 | 0.2452 (102) | 0.41155 (102) | 5.5546 (102) | 0.0134 (102) | 0.0083 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.29165 (16) | 0.5153 (16) | 4.4603 (16) | 0.02785 (16) | 0.01935 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.38055 (20) | 0.65545 (20) | 4.7578 (20) | 0.0304 (20) | 0.02065 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.2584 (12) | 0.4901 (12) | 5.7877 (12) | 0.03965 (12) | 0.0242 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.1557 (14) | 0.28215 (14) | 6.0195 (14) | 0.00375 (14) | 0.00295 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.1768 (14) | 0.26855 (14) | 5.4661 (14) | 0.0036 (14) | 0.0029 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.2239 (12) | 0.3605 (12) | 6.4628 (12) | 0.0069 (12) | 0.0039 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.26955 (14) | 0.54435 (14) | 6.4816 (14) | 0.02555 (14) | 0.0167 (14) |

## Paired measurements by condition

[Atlas](V0250_all_conditions_atlas.png) · [All observables and event times](V0250_grid_all_conditions_metrics.csv) · [Contrast panels](V0250_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1802 | 0.2558 | 6.1678 | 0.004 | 0.0033 | 43.943 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2154 | 0.324 | 6.5216 | 0.0043 | 0.0028 | 44.07 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1764 | 0.264 | 3.7185 | 0.0036 | 0.0021 | 43.978 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1363 | 0.2227 | 2.118 | 0.0089 | 0.0052 | 42.408 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2381 | 0.4736 | 4.8752 | 0.0296 | 0.0194 | 35.432 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2765 | 0.4259 | 5.5502 | 0.0177 | 0.009 | 35.323 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2708 | 0.4212 | 7.7705 | 0.0143 | 0.0129 | 43.726 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2504 | 0.5171 | 6.9604 | 0.0677 | 0.0484 | 41.549 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5146 | 0.9476 | 2.5761 | 0.066 | 0.0635 | 63.526 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3068 | 0.5885 | 2.6809 | 0.0394 | 0.0341 | 63.469 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3624 | 0.5135 | 4.4505 | 0.0839 | 0.0559 | 60.163 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.75 | 1.0012 | 3.7676 | 0.1138 | 0.0881 | 55.38 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4233 | 0.6838 | 2.1537 | 0.0261 | 0.0183 | 64.063 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4011 | 0.876 | 3.2085 | 0.0229 | 0.0193 | 64.356 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3503 | 1.2408 | 4.47 | 0.0793 | 0.0664 | 60.031 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4567 | 1.3808 | 4.5076 | 0.035 | 0.0224 | 57.462 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2181 | 0.2308 | 5.6684 | 0.0056 | 0.0047 | 77.514 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3261 | 0.3851 | 6.5839 | 0.0125 | 0.0078 | 86.768 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3835 | 0.5689 | 3.6916 | 0.0299 | 0.0271 | 127.5 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4153 | 0.5904 | 3.6949 | 0.0614 | 0.0604 | 122.08 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2118 | 0.2312 | 5.3925 | 0.0085 | 0.0071 | 73.791 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3663 | 0.4745 | 2.2325 | 0.0346 | 0.0306 | 92.174 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4243 | 0.8412 | 1.8267 | 0.0375 | 0.0319 | 100.7 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4725 | 0.7205 | 2.8915 | 0.022 | 0.0167 | 96.992 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.147 | 0.254 | 6.3554 | 0.0025 | 0.0013 | 32.886 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2725 | 0.4646 | 6.052 | 0.0221 | 0.009 | 33.942 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4582 | 0.9878 | 4.4957 | 0.0309 | 0.0245 | 64.338 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5579 | 1.2796 | 3.4277 | 0.0435 | 0.0454 | 64.585 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1475 | 0.2578 | 5.02 | 0.0041 | 0.0025 | 33.009 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3776 | 0.9353 | 3.5102 | 0.0355 | 0.012 | 44.731 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.771 | 2.6182 | 4.1618 | 0.0241 | 0.0175 | 62.001 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4059 | 1.7643 | 3.0404 | 0.0234 | 0.0206 | 61.744 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.1725 | 0.4366 | 6.57 | 0.0326 | 0.0207 | 54.725 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.6566 | 0.9958 | 32.06 | 0.8242 | 1.4227 | 72.327 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 481 | 2 | 10 | micro half split | 0.5159 | 1.8654 | 10.766 | 0.6849 | 0.5076 | 71.059 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 890 | 4 | 18 | micro half split | 0.3318 | 1.3718 | 19.638 | 1.8605 | 1.8805 | 38.171 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2974 | 0.4859 | 6.0382 | 0.0171 | 0.0088 | 32.764 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2285 | 0.3866 | 5.5183 | 0.008 | 0.0041 | 32.685 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3066 | 0.5258 | 8.3128 | 0.044 | 0.0196 | 37.816 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2979 | 0.6544 | 8.2434 | 0.0441 | 0.0426 | 35.975 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2588 | 0.4333 | 7.0835 | 0.0332 | 0.0142 | 31.881 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2444 | 0.3722 | 5.5372 | 0.0443 | 0.0361 | 31.86 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.258 | 0.4661 | 8.2586 | 0.0398 | 0.0247 | 38.442 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2703 | 0.6325 | 8.4649 | 0.0395 | 0.0341 | 37.087 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2547 | 0.5035 | 2.6093 | 0.034 | 0.0237 | 45.282 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2533 | 0.5349 | 3.344 | 0.0185 | 0.0117 | 45.633 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2865 | 0.4943 | 2.9085 | 0.0914 | 0.0524 | 55.534 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1393 | 0.2564 | 2.2922 | 0.0915 | 0.0544 | 52.308 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1709 | 0.2873 | 7.7882 | 0.0019 | 0.0011 | 32.978 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1775 | 0.3097 | 7.0522 | 0.0036 | 0.0025 | 32.988 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1673 | 0.298 | 6.4918 | 0.002 | 0.001 | 33.127 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1528 | 0.2528 | 6.194 | 0.0072 | 0.0053 | 33.101 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1554 | 0.2802 | 5.845 | 0.0053 | 0.0038 | 32.939 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1467 | 0.2526 | 5.6389 | 0.0087 | 0.0067 | 33.01 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1488 | 0.2403 | 5.3588 | 0.0078 | 0.0063 | 33.005 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1745 | 0.2841 | 5.0459 | 0.0046 | 0.0038 | 33.02 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1825 | 0.3973 | 10.195 | 0.0039 | 0.0041 | 57.922 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.156 | 0.3331 | 9.0126 | 0.0042 | 0.0034 | 47.749 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1565 | 0.315 | 6.8908 | 0.0025 | 0.0018 | 38.073 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1418 | 0.242 | 5.1157 | 0.0021 | 0.0013 | 30.995 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1462 | 0.2267 | 4.5029 | 0.0024 | 0.0016 | 21.714 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.1183 | 0.1792 | 4.2521 | 0.0016 | 0.0006 | 18.844 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.246 | 0.246 | 5.4814 | 0.0032 | 0.0028 | 86.593 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.2088 | 0.2468 | 5.639 | 0.002 | 0.0009 | 65.583 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1905 | 0.2818 | 5.4716 | 0.0068 | 0.0053 | 43.843 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1484 | 0.271 | 5.5673 | 0.0037 | 0.0024 | 28.396 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1525 | 0.3206 | 5.3429 | 0.0054 | 0.004 | 20.983 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1338 | 0.2973 | 5.3997 | 0.0037 | 0.0028 | 17.664 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1219 | 0.2755 | 5.5589 | 0.0035 | 0.003 | 18.022 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2044 | 0.2851 | 5.1812 | 0.0051 | 0.002 | 54.891 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1778 | 0.2376 | 5.1911 | 0.0107 | 0.0075 | 49.421 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1799 | 0.2661 | 5.3795 | 0.0022 | 0.0011 | 45.759 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1618 | 0.2346 | 5.3716 | 0.0033 | 0.0031 | 42.662 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2371 | 0.3746 | 5.4607 | 0.0027 | 0.0027 | 40.849 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1682 | 0.2574 | 5.6229 | 0.0029 | 0.0034 | 38.632 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1758 | 0.2651 | 16.635 | 0.0413 | 0.0347 | 36.727 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1561 | 0.2289 | 6.6033 | 0.0003 | 0.0003 | 41.499 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.156 | 0.2298 | 6.3223 | 0.0028 | 0.0022 | 41.625 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1909 | 0.2791 | 5.8701 | 0.0029 | 0.0021 | 42.148 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1756 | 0.2642 | 5.5707 | 0.0064 | 0.0047 | 43.945 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2196 | 0.3296 | 6.022 | 0.0038 | 0.0025 | 49.458 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2388 | 0.3372 | 7.9617 | 0.0077 | 0.0061 | 67.508 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3877 | 0.5721 | 9.5333 | 0.0078 | 0.0052 | 96.269 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1728 | 0.3838 | 2.4244 | 0.0037 | 0.0028 | 28.317 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2282 | 0.3949 | 3.1243 | 0.0079 | 0.0073 | 29.087 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3138 | 0.5244 | 6.8324 | 0.0074 | 0.0031 | 39.437 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3964 | 0.5431 | 15.512 | 0.0896 | 0.0605 | 71.799 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5853 | 0.6797 | 20.742 | 0.2461 | 0.1558 | 102.95 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5663 | 1.7588 | 20.672 | 0.0339 | 0.0248 | 44.264 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3728 | 1.5345 | 9.8272 | 0.0312 | 0.0246 | 43.418 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9058 | 1.0163 | 6.471 | 0.0176 | 0.0138 | 44.122 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7217 | 0.804 | 3.9753 | 0.0185 | 0.0149 | 44.006 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3564 | 0.4019 | 2.1692 | 0.0058 | 0.0045 | 43.888 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1837 | 0.2045 | 2.0286 | 0.003 | 0.002 | 43.979 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1109 | 0.1326 | 1.7234 | 0.0068 | 0.0053 | 43.869 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2467 | 0.5426 | 6.8419 | 0.0094 | 0.0037 | 34.423 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2736 | 0.4875 | 7.4052 | 0.0272 | 0.0164 | 36.003 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2217 | 0.4366 | 6.4921 | 0.0239 | 0.017 | 35.588 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2578 | 0.4456 | 7.4743 | 0.0739 | 0.0452 | 35.401 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2655 | 0.5461 | 7.3041 | 0.042 | 0.0301 | 35.082 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.667 | 1.1247 | 5.6765 | 0.0575 | 0.0574 | 59.418 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.249 | 0.6423 | 4.3898 | 0.083 | 0.0512 | 60.453 |
