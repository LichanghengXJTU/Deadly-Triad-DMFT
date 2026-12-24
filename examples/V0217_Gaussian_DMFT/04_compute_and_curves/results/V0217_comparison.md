# V0217 macro and micro comparison

Gaussian DMFT integrates observables over the predicted field law. Each condition uses R = 10000 microscopic trajectories. S1 through S6 use N = 10000. S7 varies N. The classification reference starts with a behavior offset of 0.3. Both solvers start the target offset at zero and the behavior offset at the condition's delta_m. S1 uses 0.2.

Of 104 conditions, 102 have a paired checkpoint and 2 have none. The count with exactly one checkpoint is 3. Numerical failures affected 0 conditions.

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
| All conditions | 104 | 0.36405 (102) | 0.5221 (102) | 4.0279 (102) | 0.1969 (102) | 0.1716 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.5934 (16) | 0.8929 (16) | 2.3833 (16) | 0.6614 (16) | 0.6165 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.517 (20) | 1.1338 (20) | 3.8702 (20) | 0.34685 (20) | 0.2131 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.4662 (12) | 0.77165 (12) | 2.0173 (12) | 1.1664 (12) | 1.0672 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.1712 (14) | 0.2756 (14) | 5.8064 (14) | 0.05355 (14) | 0.0911 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.187 (14) | 0.2984 (14) | 5.359 (14) | 0.11 (14) | 0.13195 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.29115 (12) | 0.41745 (12) | 5.4478 (12) | 0.0842 (12) | 0.19735 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.51095 (14) | 0.7827 (14) | 2.0636 (14) | 0.18865 (14) | 0.22305 (14) |

## Paired measurements by condition

[Atlas](V0217_all_conditions_atlas.png) · [All observables and event times](V0217_grid_all_conditions_metrics.csv) · [Contrast panels](V0217_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1838 | 0.2596 | 6.2272 | 0.0435 | 0.0878 | 43.719 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.187 | 0.2736 | 6.0964 | 0.0669 | 0.0921 | 43.783 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1568 | 0.2371 | 3.4521 | 0.0228 | 0.0065 | 43.874 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1211 | 0.1882 | 2.5463 | 0.0394 | 0.0962 | 42.151 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.363 | 0.4789 | 1.7011 | 1.0126 | 0.9941 | 75.15 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7 | 0.9447 | 3.0722 | 1.439 | 1.3342 | 75.863 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5603 | 0.8464 | 1.7884 | 1.1831 | 1.2713 | 95.058 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.745 | 0.8501 | 1.8399 | 0.1817 | 0.1388 | 102.08 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5694 | 0.8326 | 2.0124 | 0.5182 | 0.6646 | 196.77 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1823 | 1.8788 | 2.2395 | 1.2472 | 0.8498 | 197.03 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7029 | 1.0914 | 2.3196 | 2.4688 | 2.4429 | 194.99 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.8566 | 1.1211 | 2.6912 | 0.6734 | 0.1514 | 186.32 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6174 | 0.9357 | 2.2054 | 0.6494 | 0.5684 | 174.83 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9002 | 1.2222 | 2.3976 | 1.0387 | 0.9841 | 175.23 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.2021 | 2.0098 | 3.8409 | 1.805 | 1.725 | 174.73 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5471 | 1.0191 | 2.369 | 0.418 | 0.4466 | 168.44 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.2917 | 0.3093 | 5.4777 | 0.0894 | 0.1226 | 77.632 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.4492 | 0.5193 | 1.2691 | 1.2154 | 0.9638 | 111.96 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.604 | 0.8755 | 4.3263 | 0.2938 | 0.1768 | 186.83 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.9974 | 1.4717 | 3.5255 | 0.3672 | 0.3896 | 182.09 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.298 | 0.3263 | 4.8312 | 0.0345 | 0.0499 | 74.309 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.48 | 0.5506 | 2.0155 | 1.0693 | 1.1415 | 101.33 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 2.1259 | 2.6129 | 2.9435 | 0.3265 | 0.4075 | 188.83 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 1.7642 | 2.5196 | 2.1997 | 0.3193 | 0.0957 | 178.75 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1696 | 0.2775 | 6.1651 | 0.1948 | 0.1767 | 32.644 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6978 | 0.9643 | 1.9083 | 1.3919 | 1.1039 | 75.929 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.0816 | 1.3032 | 1.8145 | 0.7399 | 0.4823 | 201.51 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.6981 | 1.5232 | 2.3671 | 0.1966 | 0.3479 | 169.9 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1568 | 0.2573 | 4.9786 | 0.0447 | 0.1169 | 32.672 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3988 | 0.5596 | 2.3302 | 0.6344 | 0.9426 | 77.408 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.2019 | 2.4282 | 4.2149 | 0.5806 | 0.2494 | 202.55 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 1.1785 | 1.9606 | 2.7626 | 0.1795 | 0.082 | 170.17 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.3013 | 0.5229 | 41.558 | 1.9578 | 2.6563 | 54.061 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 2 | 1 | 1 | gaussian pole | 0.554 | 4.3214 | 8.2852 | 0.1146 | 0 | 55.507 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 1 | 1 | 1 | gaussian pole | 0.3218 | 6.4917 | 7.6759 | 0.7695 | 0 | 48.933 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 45 | 1 | 1 | gaussian pole | 0.3494 | 7.2232 | 11.734 | 0.4261 | 0 | 31.832 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3736 | 0.5305 | 1.271 | 1.1238 | 0.9907 | 75.881 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.3729 | 0.5213 | 2.4134 | 0.1044 | 0.5196 | 76.461 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5331 | 0.7864 | 1.6138 | 0.025 | 0.1097 | 95.396 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4591 | 0.6787 | 1.4454 | 0.9642 | 1.1437 | 102.84 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4499 | 0.9108 | 2.3126 | 0.1167 | 0.1713 | 76.396 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4733 | 0.7569 | 2.0406 | 1.5587 | 1.4932 | 76.208 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.5358 | 0.9324 | 2.2299 | 1.209 | 0.7806 | 95.718 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.7614 | 0.8917 | 2.1377 | 2.1724 | 1.9048 | 103.85 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4252 | 0.616 | 1.9941 | 0.9932 | 1.2582 | 77.193 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.638 | 0.8005 | 1.8139 | 1.2674 | 0.5042 | 76.683 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.9868 | 1.3103 | 2.4539 | 3.058 | 2.1212 | 98.266 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.4413 | 0.6387 | 1.5671 | 3.7909 | 3.3414 | 106.02 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.226 | 0.3329 | 7.5905 | 0.0138 | 0.0448 | 32.873 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1604 | 0.2584 | 6.7432 | 0.0101 | 0.005 | 32.903 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1525 | 0.2348 | 6.1454 | 0.0396 | 0.0639 | 32.792 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1609 | 0.2684 | 5.843 | 0.0764 | 0.1117 | 32.695 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1675 | 0.2756 | 5.7698 | 0.0675 | 0.1586 | 32.867 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.2119 | 0.3977 | 5.6734 | 0.1449 | 0.1914 | 32.796 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1663 | 0.2681 | 4.9827 | 0.2235 | 0.3082 | 32.841 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1782 | 0.2915 | 5.0342 | 0.1633 | 0.1465 | 32.821 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.227 | 0.4378 | 10.854 | 0.4867 | 0.5663 | 57.161 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.2348 | 0.4802 | 9.5385 | 0.0234 | 0.0705 | 47.613 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.1798 | 0.3053 | 6.5445 | 0.039 | 0.0482 | 38.156 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1749 | 0.2756 | 5.4569 | 0.109 | 0.118 | 30.808 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.1562 | 0.2199 | 4.4204 | 0.0103 | 0.0097 | 21.655 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.1309 | 0.1868 | 4.3831 | 0.001 | 0.0006 | 19.313 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.3055 | 0.3055 | 5.3855 | 0.1956 | 0.2148 | 86.674 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.2859 | 0.3342 | 5.3015 | 0.1981 | 0.1623 | 65.69 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2437 | 0.3346 | 5.3339 | 0.2243 | 0.1525 | 43.996 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.1503 | 0.2618 | 5.366 | 0.1046 | 0.1009 | 27.879 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.1918 | 0.362 | 5.8049 | 0.087 | 0.1387 | 20.684 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.1365 | 0.2806 | 5.4577 | 0.1977 | 0.1529 | 20.437 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1318 | 0.3398 | 5.5991 | 0.1972 | 0.1656 | 20.728 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2341 | 0.307 | 5.2045 | 0.2571 | 0.1778 | 55.089 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.23 | 0.3243 | 5.2183 | 0.0528 | 0.1073 | 49.14 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.167 | 0.2262 | 5.2152 | 0.062 | 0.0522 | 45.445 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1822 | 0.2628 | 5.1556 | 0.1075 | 0.122 | 42.681 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1798 | 0.2569 | 5.3521 | 0.041 | 0.0484 | 40.343 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1715 | 0.2529 | 6.1877 | 0.0366 | 0.0409 | 38.586 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.2004 | 0.2913 | 13.492 | 0.1125 | 0.1252 | 36.964 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1683 | 0.2312 | 6.8399 | 0.0013 | 0.0012 | 41.601 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2175 | 0.3167 | 6.3586 | 0.011 | 0.0131 | 41.629 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.199 | 0.2996 | 5.5062 | 0.0735 | 0.0961 | 42.214 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1854 | 0.2615 | 5.3893 | 0.0921 | 0.097 | 43.756 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1932 | 0.273 | 5.7569 | 0.1709 | 0.2228 | 49.725 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2728 | 0.4055 | 7.3645 | 0.0763 | 0.1719 | 66.72 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3095 | 0.4294 | 8.3993 | 0.2137 | 0.3457 | 95.063 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.4711 | 0.8634 | 1.6757 | 0.0367 | 0.0373 | 76.665 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3997 | 0.6162 | 1.561 | 0.3601 | 0.3848 | 76.495 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5679 | 0.7163 | 2.0745 | 0.0536 | 0.2337 | 76.111 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.5243 | 0.6121 | 1.5635 | 3.1622 | 4.054 | 78.272 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7625 | 0.8456 | 3.3667 | 3.0918 | 3.9419 | 110.2 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.5651 | 1.7673 | 21.704 | 0.1319 | 0.1348 | 44.054 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.383 | 1.5543 | 10.162 | 0.0346 | 0.0133 | 43.208 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.9159 | 1.0272 | 6.5846 | 0.0789 | 0.0847 | 44.159 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.716 | 0.7968 | 4.493 | 0.0394 | 0.0802 | 43.904 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3651 | 0.4206 | 2.2286 | 0.0177 | 0.0079 | 43.637 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.2055 | 0.2506 | 1.5941 | 0.0275 | 0.0168 | 43.851 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1265 | 0.1727 | 2.2628 | 0.0469 | 0.016 | 44.059 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.5691 | 0.9668 | 1.8987 | 0.3246 | 0.85 | 74.465 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4383 | 0.7686 | 1.7796 | 1.2661 | 1.0707 | 76.173 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2872 | 0.4874 | 1.6695 | 2.5889 | 1.8271 | 75.563 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.4528 | 0.5685 | 1.4998 | 1.0494 | 1.2676 | 76.808 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.2318 | 0.381 | 1.2865 | 0.2454 | 0.3113 | 76.414 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.9304 | 1.4492 | 2.529 | 0.9351 | 0.4661 | 196.18 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.6476 | 1.2897 | 1.772 | 2.0183 | 1.1583 | 199.7 |
