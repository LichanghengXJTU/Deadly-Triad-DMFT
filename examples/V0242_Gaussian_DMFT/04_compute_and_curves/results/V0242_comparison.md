# V0242 macro and micro comparison

Gaussian DMFT integrates observables over the predicted field law. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2. Each microscopic replica uses one rollout of B transitions per update (CUDA paths = 1, horizon = B). The R replicas evolve independently. Their average estimates the observables after the update.

Of 104 conditions, 102 have a paired checkpoint and 2 have none. The count with exactly one checkpoint is 1. Numerical failures affected 0 conditions.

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
| All conditions | 104 | 0.2181 (102) | 0.39745 (102) | 3.3784 (102) | 0.0106 (102) | 0.00745 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.29145 (16) | 0.5425 (16) | 2.149 (16) | 0.03825 (16) | 0.0241 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.32475 (20) | 0.61975 (20) | 2.9312 (20) | 0.03285 (20) | 0.0286 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.2483 (12) | 0.4903 (12) | 2.2722 (12) | 0.0442 (12) | 0.0254 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.1545 (14) | 0.27915 (14) | 6.0555 (14) | 0.0038 (14) | 0.003 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.17605 (14) | 0.26515 (14) | 5.539 (14) | 0.00325 (14) | 0.0028 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.2205 (12) | 0.33725 (12) | 5.7504 (12) | 0.0051 (12) | 0.00395 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.26865 (14) | 0.5882 (14) | 2.4345 (14) | 0.0201 (14) | 0.0143 (14) |

## Paired measurements by condition

[Atlas](V0242_all_conditions_atlas.png) · [All observables and event times](V0242_grid_all_conditions_metrics.csv) · [Contrast panels](V0242_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1806 | 0.2568 | 6.16 | 0.004 | 0.0034 | 43.801 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2165 | 0.3262 | 6.5235 | 0.0042 | 0.0028 | 43.935 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1755 | 0.2631 | 3.7255 | 0.0036 | 0.0021 | 43.815 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1324 | 0.2151 | 2.148 | 0.0088 | 0.0051 | 42.188 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2067 | 0.4503 | 2.15 | 0.0105 | 0.0045 | 41.064 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2772 | 0.4777 | 1.9093 | 0.0118 | 0.0051 | 40.827 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1819 | 0.3099 | 2.5121 | 0.0091 | 0.0074 | 50.497 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1954 | 0.3733 | 2.0551 | 0.1063 | 0.0345 | 47.391 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4213 | 1.0714 | 2.6192 | 0.1514 | 0.1218 | 65.936 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3057 | 0.6073 | 1.9616 | 0.1403 | 0.0908 | 66.039 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3881 | 0.6847 | 1.6566 | 0.0912 | 0.0565 | 61.82 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5979 | 0.8022 | 2.2329 | 0.4342 | 0.3024 | 57.16 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3863 | 0.7329 | 1.9966 | 0.0669 | 0.0376 | 64.312 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3723 | 0.7904 | 1.9558 | 0.0303 | 0.0161 | 64.554 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3529 | 1.287 | 1.8242 | 0.0462 | 0.0494 | 60.41 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3406 | 1.3145 | 2.597 | 0.0926 | 0.0321 | 57.22 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2177 | 0.2303 | 5.7012 | 0.0056 | 0.0047 | 77.495 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2881 | 0.3263 | 2.1148 | 0.0101 | 0.008 | 112.37 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3589 | 0.5658 | 2.1202 | 0.0308 | 0.014 | 114.45 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.434 | 0.616 | 1.9195 | 0.0547 | 0.0541 | 114.67 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.212 | 0.2315 | 5.4693 | 0.0084 | 0.007 | 73.774 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.3915 | 0.5085 | 1.876 | 0.0341 | 0.0294 | 100.58 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4144 | 0.8578 | 2.0394 | 0.0406 | 0.0346 | 92.254 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4745 | 0.7251 | 2.5332 | 0.0235 | 0.0178 | 93.005 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1463 | 0.2523 | 6.357 | 0.0025 | 0.0013 | 32.66 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.254 | 0.5153 | 2.286 | 0.053 | 0.0314 | 31.971 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4365 | 1.12 | 2.9673 | 0.1378 | 0.0867 | 68.353 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6069 | 1.4058 | 2.1898 | 0.085 | 0.0649 | 65.043 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1471 | 0.2569 | 5.1768 | 0.0042 | 0.0026 | 32.776 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.218 | 0.6235 | 2.8952 | 0.0308 | 0.0278 | 32.001 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5519 | 2.3778 | 4.1125 | 0.0695 | 0.0423 | 64.129 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3953 | 1.6975 | 2.5038 | 0.0312 | 0.0156 | 62.391 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.1757 | 0.4487 | 6.3538 | 0.0316 | 0.0216 | 53.97 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.2023 | 0.8381 | 6.0669 | 2.9568 | 2.7718 | 56.237 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 227 | 1 | 5 | micro half split | 0.2906 | 5.9769 | 7.6673 | 1.9561 | 1.1756 | 50 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.7016 | 1.7649 | 7.7331 | 3.7569 | 3.724 | 42.989 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2473 | 0.4563 | 2.263 | 0.0439 | 0.0207 | 31.732 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1535 | 0.3247 | 2.3915 | 0.0341 | 0.0209 | 31.635 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3061 | 0.4835 | 2.123 | 0.0281 | 0.0143 | 36.726 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2196 | 0.5247 | 1.437 | 0.1314 | 0.0569 | 34.4 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2909 | 0.4412 | 2.4034 | 0.0091 | 0.005 | 31.717 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.228 | 0.3831 | 2.5589 | 0.0133 | 0.0094 | 31.476 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.274 | 0.5651 | 2.2352 | 0.0532 | 0.0277 | 36.473 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3204 | 0.7295 | 2.2815 | 0.1202 | 0.0562 | 34.184 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2114 | 0.4971 | 2.5534 | 0.0445 | 0.0311 | 31.638 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2679 | 0.5988 | 2.4837 | 0.0313 | 0.0231 | 31.99 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2493 | 0.531 | 1.8995 | 0.1435 | 0.0839 | 36.791 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1316 | 0.2006 | 1.4913 | 0.132 | 0.0739 | 35.698 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1686 | 0.2824 | 7.8172 | 0.002 | 0.0011 | 32.761 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1745 | 0.3015 | 7.0385 | 0.0036 | 0.0025 | 32.756 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1677 | 0.2998 | 6.4725 | 0.002 | 0.0009 | 32.882 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1519 | 0.2509 | 6.2308 | 0.0073 | 0.0055 | 32.861 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1545 | 0.2784 | 5.8802 | 0.0055 | 0.004 | 32.7 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1457 | 0.2513 | 5.7294 | 0.0086 | 0.0065 | 32.764 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1498 | 0.2434 | 5.4622 | 0.0078 | 0.0063 | 32.775 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.172 | 0.2799 | 5.1975 | 0.0049 | 0.0041 | 32.783 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1812 | 0.3952 | 10.212 | 0.004 | 0.0042 | 57.531 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1554 | 0.3323 | 9.0201 | 0.0043 | 0.0035 | 47.475 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1545 | 0.3099 | 6.9156 | 0.0026 | 0.0019 | 37.855 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.143 | 0.2447 | 5.1747 | 0.0022 | 0.0014 | 30.846 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1453 | 0.2247 | 4.6296 | 0.0025 | 0.0017 | 21.599 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.1186 | 0.1795 | 4.3523 | 0.0015 | 0.0006 | 18.777 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.2459 | 0.2459 | 5.5368 | 0.0032 | 0.0028 | 86.593 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.2081 | 0.246 | 5.6861 | 0.002 | 0.0009 | 65.526 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1905 | 0.2822 | 5.5412 | 0.0067 | 0.0052 | 43.692 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1471 | 0.2662 | 5.6775 | 0.0037 | 0.0024 | 28.099 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1493 | 0.3113 | 5.4762 | 0.0054 | 0.004 | 20.58 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1349 | 0.3064 | 5.6137 | 0.0031 | 0.0024 | 17.54 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1222 | 0.269 | 5.6864 | 0.0032 | 0.0027 | 17.849 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2044 | 0.2849 | 5.2698 | 0.0053 | 0.0022 | 54.832 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1787 | 0.2391 | 5.2667 | 0.0107 | 0.0075 | 49.34 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1768 | 0.2605 | 5.4131 | 0.0022 | 0.0012 | 45.663 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1621 | 0.2353 | 5.3957 | 0.0033 | 0.0031 | 42.562 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2337 | 0.3676 | 5.4581 | 0.0028 | 0.0028 | 40.713 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1674 | 0.2557 | 5.6172 | 0.0029 | 0.0034 | 38.525 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1753 | 0.2641 | 16.527 | 0.0413 | 0.0347 | 36.599 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1554 | 0.2283 | 6.6344 | 0.0004 | 0.0003 | 41.288 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1565 | 0.2307 | 6.3673 | 0.0027 | 0.0022 | 41.431 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1905 | 0.2778 | 5.9004 | 0.0027 | 0.0019 | 41.973 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1748 | 0.2631 | 5.6004 | 0.0063 | 0.0047 | 43.81 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2228 | 0.3362 | 6.0616 | 0.0039 | 0.0027 | 49.432 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2377 | 0.3356 | 7.9654 | 0.0078 | 0.0063 | 67.75 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4002 | 0.5926 | 9.6026 | 0.0092 | 0.0064 | 97.052 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1885 | 0.436 | 2.2032 | 0.0019 | 0.0016 | 30.519 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2182 | 0.3383 | 1.8528 | 0.0032 | 0.0032 | 30.79 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2917 | 0.427 | 1.7564 | 0.0099 | 0.0049 | 43.562 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3088 | 0.4351 | 2.4626 | 0.4027 | 0.2295 | 77.962 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4695 | 0.5577 | 2.7766 | 0.5719 | 0.3954 | 110.26 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5652 | 1.7571 | 20.763 | 0.0339 | 0.0248 | 44.163 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.373 | 1.535 | 9.8776 | 0.0312 | 0.0246 | 43.309 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9062 | 1.0171 | 6.477 | 0.0176 | 0.0138 | 43.997 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7221 | 0.8044 | 4.0116 | 0.0183 | 0.0148 | 43.826 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3564 | 0.402 | 2.2097 | 0.0057 | 0.0044 | 43.747 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1838 | 0.2045 | 2.0516 | 0.0032 | 0.0022 | 43.829 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1103 | 0.1313 | 1.7172 | 0.0068 | 0.0054 | 43.749 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1891 | 0.3997 | 2.3276 | 0.0225 | 0.0093 | 33.647 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2437 | 0.5149 | 1.9968 | 0.015 | 0.0123 | 34.572 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2613 | 0.5668 | 3.0314 | 0.0219 | 0.015 | 34.438 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2591 | 0.4967 | 1.7876 | 0.0586 | 0.0343 | 34.446 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.27 | 0.6096 | 2.5415 | 0.0171 | 0.0077 | 33.911 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.6504 | 1.2644 | 2.5643 | 0.3349 | 0.2225 | 61.191 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2673 | 0.7466 | 1.3629 | 0.1168 | 0.0917 | 61.973 |
