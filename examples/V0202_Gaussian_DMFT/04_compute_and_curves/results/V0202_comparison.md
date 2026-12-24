# V0202 macro and micro comparison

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
| All conditions | 104 | 0.07975 (102) | 0.20045 (102) | 5.1508 (102) | 0.01835 (102) | 0.01215 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.0931 (16) | 0.3113 (16) | 3.4674 (16) | 0.0279 (16) | 0.02 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.10665 (20) | 0.481 (20) | 4.866 (20) | 0.0287 (20) | 0.0261 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.08415 (12) | 0.2162 (12) | 21.117 (12) | 0.0282 (12) | 0.0194 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.06785 (14) | 0.1653 (14) | 5.2432 (14) | 0.0053 (14) | 0.0041 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.0657 (14) | 0.1685 (14) | 4.843 (14) | 0.00295 (14) | 0.00215 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.0685 (12) | 0.1861 (12) | 6.1796 (12) | 0.00545 (12) | 0.0042 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.1142 (14) | 0.32735 (14) | 4.6049 (14) | 0.0262 (14) | 0.0175 (14) |

## Paired measurements by condition

[Atlas](V0202_all_conditions_atlas.png) · [All observables and event times](V0202_grid_all_conditions_metrics.csv) · [Contrast panels](V0202_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0674 | 0.1636 | 5.5537 | 0.0023 | 0.0016 | 9.3527 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0662 | 0.1682 | 5.6987 | 0.0015 | 0.0009 | 9.3877 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0558 | 0.1366 | 4.0084 | 0.006 | 0.0043 | 9.0396 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.051 | 0.1414 | 2.4235 | 0.0074 | 0.0056 | 7.6331 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0841 | 0.1927 | 20.308 | 0.0198 | 0.0149 | 11.294 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0796 | 0.1943 | 20.111 | 0.0094 | 0.0045 | 11.337 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0874 | 0.1947 | 13.974 | 0.022 | 0.0199 | 10.355 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0873 | 0.2789 | 20.793 | 0.0339 | 0.0226 | 9.8149 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1101 | 0.5964 | 3.5797 | 0.035 | 0.0255 | 17.436 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1453 | 0.5177 | 3.168 | 0.0859 | 0.0683 | 17.379 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1182 | 0.3762 | 3.0178 | 0.0434 | 0.0355 | 13.8 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1414 | 0.6085 | 2.509 | 0.0726 | 0.0751 | 14.351 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1056 | 0.49 | 3.0581 | 0.0213 | 0.0176 | 17.141 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1496 | 0.5138 | 3.3551 | 0.0417 | 0.0371 | 17.198 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1074 | 0.7056 | 3.1111 | 0.0338 | 0.0213 | 13.653 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0988 | 0.3437 | 2.2616 | 0.0403 | 0.0201 | 14.186 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0517 | 0.1275 | 5.0627 | 0.0017 | 0.0014 | 8.8453 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0687 | 0.1664 | 22.791 | 0.0169 | 0.0109 | 10.513 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1379 | 0.484 | 2.8119 | 0.0375 | 0.0378 | 14.925 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1105 | 0.5015 | 3.09 | 0.0314 | 0.027 | 14.85 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0538 | 0.1375 | 4.6693 | 0.0042 | 0.0036 | 8.511 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0588 | 0.1694 | 14.548 | 0.0234 | 0.0218 | 9.8131 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0747 | 0.3586 | 2.7379 | 0.0259 | 0.0252 | 12.853 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1028 | 0.478 | 2.5936 | 0.0137 | 0.0086 | 12.82 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0694 | 0.1677 | 5.645 | 0.0049 | 0.0038 | 9.7839 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0808 | 0.1995 | 20.221 | 0.026 | 0.0144 | 11.966 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1687 | 0.8403 | 3.2361 | 0.0381 | 0.0319 | 18.296 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1313 | 0.6078 | 3.359 | 0.0349 | 0.0296 | 18.016 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0636 | 0.1711 | 4.3837 | 0.0095 | 0.0069 | 9.9489 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0823 | 0.211 | 21.593 | 0.0808 | 0.0532 | 11.866 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1114 | 0.6051 | 3.0645 | 0.0229 | 0.0129 | 16.624 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1257 | 0.5774 | 3.0934 | 0.0441 | 0.0272 | 16.271 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 548 | 3 | 11 | micro half split | 0.4205 | 1.055 | 15.254 | 0.5245 | 0.3008 | 23.134 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 533 | 3 | 11 | micro half split | 1.1537 | 2.2742 | 45.293 | 0.698 | 0.5322 | 34.325 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 2.7778 | 4.5156 | 25.032 | 2.8918 | 2.379 | 63.146 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 932 | 4 | 19 | micro half split | 2.1729 | 4.0309 | 24.957 | 0.6922 | 0.4581 | 57.056 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0876 | 0.2531 | 20.902 | 0.067 | 0.0442 | 11.936 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0799 | 0.2181 | 21.28 | 0.0282 | 0.0147 | 11.93 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0829 | 0.2286 | 16.362 | 0.0282 | 0.0185 | 11.062 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0983 | 0.1913 | 21.33 | 0.026 | 0.0159 | 10.616 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0835 | 0.2348 | 22.077 | 0.0273 | 0.0177 | 11.952 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0742 | 0.1941 | 22.666 | 0.0255 | 0.0164 | 11.967 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0682 | 0.1804 | 16.808 | 0.0259 | 0.0133 | 11.171 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.048 | 0.1069 | 21.105 | 0.0219 | 0.0203 | 10.706 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0848 | 0.2143 | 21.128 | 0.0837 | 0.0709 | 11.913 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1059 | 0.2451 | 21.641 | 0.0683 | 0.0448 | 11.9 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1392 | 0.3016 | 16.773 | 0.0838 | 0.0623 | 11.476 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0883 | 0.1879 | 16.062 | 0.058 | 0.0626 | 11.073 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0772 | 0.178 | 7.5308 | 0.0045 | 0.0036 | 9.6749 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0801 | 0.2296 | 6.3111 | 0.0047 | 0.0036 | 9.7186 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0602 | 0.1513 | 5.6593 | 0.0015 | 0.0005 | 9.7689 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0625 | 0.1575 | 5.3281 | 0.0059 | 0.0046 | 9.7967 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0733 | 0.1728 | 5.1584 | 0.0074 | 0.006 | 9.8327 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0609 | 0.1571 | 4.9393 | 0.0017 | 0.0012 | 9.8813 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0683 | 0.1777 | 4.7419 | 0.0065 | 0.0052 | 9.918 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.071 | 0.1492 | 4.3869 | 0.007 | 0.0055 | 9.9595 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.095 | 0.3778 | 9.8789 | 0.0116 | 0.0091 | 13.849 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.0836 | 0.3637 | 7.6504 | 0.0038 | 0.0023 | 9.9291 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.0674 | 0.2596 | 5.4962 | 0.0072 | 0.006 | 10.02 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0647 | 0.1578 | 4.6186 | 0.0067 | 0.005 | 9.3644 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.0448 | 0.1295 | 4.4626 | 0.0016 | 0.0009 | 6.6818 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0405 | 0.1204 | 4.1049 | 0.0021 | 0.0012 | 4.7071 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.0573 | 0.1347 | 4.6333 | 0.0031 | 0.0022 | 9.4196 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.0735 | 0.1534 | 4.858 | 0.0018 | 0.0009 | 9.4206 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0758 | 0.1741 | 4.8589 | 0.0023 | 0.0015 | 9.4755 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.063 | 0.1732 | 4.8082 | 0.0033 | 0.0021 | 9.5561 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.0663 | 0.1777 | 4.8414 | 0.0031 | 0.0022 | 9.7461 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.0652 | 0.1664 | 4.7392 | 0.0024 | 0.0019 | 10.105 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.0752 | 0.2199 | 4.4302 | 0.0021 | 0.0011 | 10.563 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0734 | 0.2156 | 4.4472 | 0.0071 | 0.0045 | 12.771 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0648 | 0.1694 | 4.8447 | 0.0069 | 0.0049 | 10.462 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0662 | 0.1676 | 4.6066 | 0.0041 | 0.0034 | 9.0684 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0519 | 0.1299 | 5.0274 | 0.0012 | 0.0009 | 8.2705 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0532 | 0.1445 | 4.924 | 0.0028 | 0.0027 | 8.1002 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0519 | 0.1503 | 10.074 | 0.0014 | 0.0015 | 8.7637 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0968 | 0.276 | 88.266 | 0.0504 | 0.0448 | 11.92 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0499 | 0.1241 | 5.0791 | 0.0003 | 0.0002 | 8.0479 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0604 | 0.1447 | 4.9549 | 0.0023 | 0.0018 | 8.1621 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0538 | 0.1334 | 4.7888 | 0.0031 | 0.0023 | 8.6442 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0571 | 0.1418 | 5.1431 | 0.0022 | 0.0014 | 9.45 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0768 | 0.1925 | 5.7317 | 0.0046 | 0.0041 | 11.306 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.116 | 0.3835 | 7.9734 | 0.0063 | 0.0052 | 15.267 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1564 | 0.3539 | 9.3233 | 0.0077 | 0.0043 | 20.108 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0417 | 0.1678 | 3.7404 | 0.0032 | 0.0022 | 5.6176 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0627 | 0.1797 | 6.6275 | 0.0206 | 0.0171 | 8.929 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0743 | 0.1947 | 23.134 | 0.0231 | 0.0204 | 11.123 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1015 | 0.195 | 42.968 | 0.0837 | 0.0538 | 12.722 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3328 | 0.4258 | 48.322 | 0.1069 | 0.1141 | 18.498 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3469 | 1.7396 | 10.505 | 0.026 | 0.0192 | 9.2047 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1971 | 1.5439 | 5.3065 | 0.0264 | 0.0208 | 9.1823 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7873 | 1.0057 | 3.9033 | 0.0141 | 0.0111 | 9.3344 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6296 | 0.8011 | 2.9573 | 0.0142 | 0.0115 | 9.3912 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.3077 | 0.4179 | 1.8545 | 0.0019 | 0.0014 | 9.3823 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1595 | 0.2231 | 1.6544 | 0.0022 | 0.0019 | 9.3746 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0756 | 0.11 | 1.6182 | 0.0034 | 0.0026 | 9.3786 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0967 | 0.2255 | 20.701 | 0.0663 | 0.0434 | 11.119 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0857 | 0.212 | 21.576 | 0.0275 | 0.0208 | 11.344 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0761 | 0.18 | 21.337 | 0.0314 | 0.0158 | 11.51 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0891 | 0.2014 | 22.323 | 0.0784 | 0.0535 | 11.573 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0743 | 0.2368 | 22.712 | 0.0216 | 0.0128 | 11.648 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1317 | 0.8224 | 3.0347 | 0.1112 | 0.0762 | 13.979 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0763 | 0.5663 | 3.3714 | 0.0854 | 0.0602 | 14.42 |
