# V0214 macro and micro comparison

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
| All conditions | 104 | 0.08335 (102) | 0.2112 (102) | 3.9348 (102) | 0.0184 (102) | 0.0122 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.09315 (16) | 0.3068 (16) | 3.428 (16) | 0.02795 (16) | 0.021 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.1063 (20) | 0.4822 (20) | 4.3243 (20) | 0.02885 (20) | 0.026 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.0861 (12) | 0.21795 (12) | 15.058 (12) | 0.02765 (12) | 0.01895 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.07245 (14) | 0.17005 (14) | 3.8757 (14) | 0.0053 (14) | 0.00415 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.07195 (14) | 0.1732 (14) | 3.3947 (14) | 0.00295 (14) | 0.00215 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.0694 (12) | 0.18575 (12) | 4.7948 (12) | 0.0054 (12) | 0.00415 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.1184 (14) | 0.3279 (14) | 3.5066 (14) | 0.02615 (14) | 0.01785 (14) |

## Paired measurements by condition

[Atlas](V0214_all_conditions_atlas.png) · [All observables and event times](V0214_grid_all_conditions_metrics.csv) · [Contrast panels](V0214_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0713 | 0.1677 | 4.646 | 0.0023 | 0.0015 | 9.6335 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0684 | 0.1706 | 4.6304 | 0.0015 | 0.0009 | 9.6744 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0571 | 0.1379 | 3.7272 | 0.006 | 0.0043 | 9.3645 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0561 | 0.1468 | 2.1523 | 0.0073 | 0.0055 | 8.1709 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0842 | 0.1928 | 18.912 | 0.0199 | 0.0148 | 11.376 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0824 | 0.1974 | 18.613 | 0.0095 | 0.0044 | 11.423 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0898 | 0.1976 | 12.174 | 0.0224 | 0.0204 | 10.508 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0833 | 0.2747 | 19.527 | 0.0335 | 0.0221 | 9.9778 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.11 | 0.596 | 3.5652 | 0.0358 | 0.0258 | 17.58 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1448 | 0.516 | 3.1374 | 0.0868 | 0.0688 | 17.524 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1176 | 0.3745 | 3.0122 | 0.0443 | 0.0359 | 13.958 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1444 | 0.6104 | 2.3768 | 0.0731 | 0.0758 | 14.559 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1034 | 0.4854 | 3.0355 | 0.0215 | 0.0178 | 17.261 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1469 | 0.5069 | 3.2907 | 0.0418 | 0.0372 | 17.323 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1099 | 0.7094 | 2.9925 | 0.0358 | 0.0227 | 13.768 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0965 | 0.3389 | 2.1572 | 0.043 | 0.0216 | 14.366 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0518 | 0.1277 | 4.6328 | 0.0017 | 0.0014 | 8.9607 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0658 | 0.1635 | 21.622 | 0.0169 | 0.0108 | 10.49 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1407 | 0.4877 | 2.7604 | 0.038 | 0.0382 | 14.975 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1106 | 0.5012 | 3.0781 | 0.0317 | 0.0272 | 14.885 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0553 | 0.1391 | 4.453 | 0.0042 | 0.0036 | 8.632 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0586 | 0.1692 | 12.256 | 0.0233 | 0.0217 | 9.8391 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.076 | 0.3599 | 2.7916 | 0.026 | 0.0253 | 12.874 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.102 | 0.4767 | 2.5563 | 0.0138 | 0.0087 | 12.837 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0833 | 0.1822 | 4.1955 | 0.0049 | 0.0037 | 10.21 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0845 | 0.2035 | 17.814 | 0.0256 | 0.0142 | 12.189 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1523 | 0.8083 | 3.1944 | 0.0371 | 0.0315 | 18.467 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1323 | 0.6075 | 3.3296 | 0.035 | 0.0295 | 18.163 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0639 | 0.1714 | 2.7011 | 0.0095 | 0.007 | 10.685 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0909 | 0.2197 | 11.417 | 0.0778 | 0.0511 | 12.387 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1108 | 0.6046 | 3.2276 | 0.0229 | 0.0129 | 16.987 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1281 | 0.5797 | 3.0995 | 0.0431 | 0.0267 | 16.578 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 361 | 2 | 8 | micro half split | 0.2785 | 1.2301 | 15.066 | 0.2343 | 0.1166 | 30.886 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 470 | 2 | 10 | micro half split | 2.1547 | 3.838 | 11.112 | 0.4284 | 0.3341 | 41.093 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 531 | 3 | 11 | micro half split | 2.2729 | 5.1735 | 24.397 | 2.4214 | 2.0967 | 74.737 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 578 | 3 | 12 | micro half split | 3.143 | 5.6574 | 23.801 | 0.902 | 0.7483 | 75.985 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0842 | 0.2497 | 17.38 | 0.0675 | 0.0445 | 12.213 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0786 | 0.2166 | 17.921 | 0.0278 | 0.0145 | 12.195 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0834 | 0.2291 | 12.987 | 0.027 | 0.0175 | 11.48 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0889 | 0.1816 | 18.622 | 0.0255 | 0.0156 | 11.118 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.088 | 0.2398 | 17.129 | 0.0272 | 0.0177 | 12.276 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0983 | 0.2193 | 17.39 | 0.0248 | 0.0159 | 12.29 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0678 | 0.1799 | 12.799 | 0.0275 | 0.0146 | 11.672 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0677 | 0.1276 | 17.415 | 0.0217 | 0.0202 | 11.28 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0706 | 0.1999 | 11.352 | 0.0851 | 0.0718 | 12.433 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1106 | 0.2499 | 11.599 | 0.0661 | 0.0433 | 12.42 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1573 | 0.3203 | 10.183 | 0.0838 | 0.0624 | 12.209 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1035 | 0.2031 | 10.155 | 0.0573 | 0.0622 | 12.244 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0777 | 0.1784 | 7.2878 | 0.0046 | 0.0037 | 9.845 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0812 | 0.2307 | 5.3691 | 0.0047 | 0.0036 | 10.04 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0612 | 0.1524 | 4.2137 | 0.0015 | 0.0005 | 10.196 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0682 | 0.1634 | 3.8915 | 0.0059 | 0.0046 | 10.276 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0757 | 0.1752 | 3.5966 | 0.0075 | 0.0061 | 10.358 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0687 | 0.1649 | 3.2567 | 0.0017 | 0.0012 | 10.462 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0968 | 0.2067 | 3.4439 | 0.0065 | 0.0052 | 10.569 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0761 | 0.1544 | 2.4853 | 0.007 | 0.0055 | 10.696 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.1118 | 0.3946 | 11.556 | 0.0141 | 0.0112 | 13.849 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.1127 | 0.393 | 4.538 | 0.0037 | 0.0021 | 12.606 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.0692 | 0.2614 | 3.2456 | 0.0072 | 0.006 | 11.128 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0661 | 0.1593 | 3.1844 | 0.0067 | 0.005 | 9.8626 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.0445 | 0.1291 | 3.8802 | 0.0016 | 0.0009 | 6.8182 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0428 | 0.1239 | 3.8712 | 0.0021 | 0.0012 | 4.8197 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.0576 | 0.1351 | 3.2904 | 0.0031 | 0.0022 | 9.7729 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.0752 | 0.1551 | 3.4763 | 0.0018 | 0.0009 | 9.7787 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0887 | 0.1874 | 3.3895 | 0.0023 | 0.0015 | 9.8784 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.0738 | 0.1842 | 3.3999 | 0.0033 | 0.0021 | 10.065 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.0701 | 0.1819 | 3.3786 | 0.0032 | 0.0022 | 10.423 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.0668 | 0.1681 | 3.0297 | 0.0023 | 0.0018 | 11.113 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.1187 | 0.2643 | 2.5975 | 0.0022 | 0.0012 | 12.001 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0745 | 0.2167 | 2.2917 | 0.0071 | 0.0044 | 14.221 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0622 | 0.1667 | 3.1669 | 0.0069 | 0.005 | 11.3 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0764 | 0.1783 | 3.4388 | 0.0041 | 0.0033 | 9.4156 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0516 | 0.1296 | 4.7751 | 0.0012 | 0.0009 | 8.3253 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0532 | 0.1445 | 4.5135 | 0.0028 | 0.0027 | 8.0886 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0513 | 0.1497 | 9.0686 | 0.0014 | 0.0015 | 8.9499 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.1814 | 0.3628 | 105.63 | 0.0549 | 0.0484 | 12.646 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0506 | 0.1249 | 3.2833 | 0.0003 | 0.0002 | 8.4606 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0614 | 0.1456 | 3.3442 | 0.0023 | 0.0018 | 8.5827 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0563 | 0.1359 | 3.4723 | 0.0031 | 0.0023 | 9.0495 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0573 | 0.142 | 3.6899 | 0.0022 | 0.0014 | 9.824 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0774 | 0.1931 | 3.9781 | 0.0046 | 0.004 | 11.649 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1221 | 0.3897 | 5.6115 | 0.0062 | 0.0052 | 15.55 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1606 | 0.3582 | 7.661 | 0.0077 | 0.0043 | 20.345 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0423 | 0.1687 | 3.7111 | 0.0032 | 0.0022 | 5.6478 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0612 | 0.1784 | 6.3129 | 0.0205 | 0.0171 | 8.9945 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0793 | 0.1998 | 19.607 | 0.0227 | 0.0201 | 11.319 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1009 | 0.1944 | 36.983 | 0.0964 | 0.0639 | 12.926 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.255 | 0.3474 | 42.899 | 0.1607 | 0.1513 | 18.09 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3459 | 1.7385 | 7.332 | 0.026 | 0.0192 | 9.4938 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1969 | 1.5437 | 3.8463 | 0.0263 | 0.0208 | 9.4801 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7856 | 1.0039 | 3.167 | 0.0141 | 0.0111 | 9.6137 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6302 | 0.8018 | 2.3929 | 0.0142 | 0.0115 | 9.6804 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3078 | 0.418 | 1.5243 | 0.002 | 0.0015 | 9.6715 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1596 | 0.2232 | 1.4274 | 0.0023 | 0.0019 | 9.6619 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0761 | 0.1104 | 1.5213 | 0.0033 | 0.0025 | 9.6633 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1025 | 0.2316 | 15.505 | 0.0647 | 0.0437 | 11.433 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0893 | 0.2157 | 16.386 | 0.0282 | 0.0208 | 11.647 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0786 | 0.1825 | 16.313 | 0.034 | 0.0165 | 11.812 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.107 | 0.2198 | 16.941 | 0.0799 | 0.055 | 11.887 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0753 | 0.2378 | 17.09 | 0.0238 | 0.0144 | 11.952 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1298 | 0.8185 | 2.8104 | 0.1104 | 0.0749 | 14.289 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0741 | 0.5635 | 3.0976 | 0.0875 | 0.0614 | 14.775 |
