# V0210 macro and micro comparison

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
| All conditions | 104 | 0.0823 (102) | 0.22945 (102) | 4.2956 (102) | 0.02145 (102) | 0.0113 (102) |
| Environment and feature family at the S1 settings (4 x 4) | 16 | 0.10215 (16) | 0.28345 (16) | 3.202 (16) | 0.03325 (16) | 0.0191 (16) |
| Cross-Environment x Canonical Deadly-Triad Base Archetypes (4x5) | 20 | 0.10795 (20) | 0.4712 (20) | 3.8591 (20) | 0.03285 (20) | 0.02575 (20) |
| Feature family and discount in E2 (4 x 3, origin trace threshold near 0.9345) | 12 | 0.0927 (12) | 0.2295 (12) | 3.7104 (12) | 0.03445 (12) | 0.02095 (12) |
| Controlled Single-Knob Bootstrapping gamma & Batch-Noise B Sweeps | 14 | 0.06785 (14) | 0.16785 (14) | 5.1914 (14) | 0.0053 (14) | 0.0041 (14) |
| Behavior Policy Mismatch: Wide Mean Shift & Bidirectional Variance Ratio (Including Narrow-mu Pole) | 16 | 0.0656 (14) | 0.17025 (14) | 4.7494 (14) | 0.00295 (14) | 0.0021 (14) |
| Actor-Critic Two-Timescale Imbalance (eta_pi / eta_w) & Joint Step-Size Ceiling | 12 | 0.06935 (12) | 0.2043 (12) | 4.8614 (12) | 0.0054 (12) | 0.00415 (12) |
| Low-Dimensional Rank Collapse (N < S=128) & Finite-Width 1/sqrt(N) Convergence to Asymptotic DMFT | 14 | 0.1254 (14) | 0.34625 (14) | 3.2736 (14) | 0.0262 (14) | 0.0197 (14) |

## Paired measurements by condition

[Atlas](V0210_all_conditions_atlas.png) · [All observables and event times](V0210_grid_all_conditions_metrics.csv) · [Contrast panels](V0210_contrast_lines_panels.png)

End gives the last eligible transition. The J pairs column counts paired return evaluations. Dynamics, charge, noise, both J errors and peak spread are percentages.

| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1_EF_E1_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0674 | 0.1626 | 5.5551 | 0.0023 | 0.0015 | 9.3807 |
| `S1_EF_E1_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0661 | 0.1667 | 5.6814 | 0.0015 | 0.0009 | 9.4173 |
| `S1_EF_E1_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.056 | 0.1362 | 4.0127 | 0.0061 | 0.0043 | 9.0727 |
| `S1_EF_E1_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0505 | 0.1369 | 2.4137 | 0.0072 | 0.0055 | 7.6755 |
| `S1_EF_E2_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1049 | 0.2562 | 3.3356 | 0.0229 | 0.0149 | 12.532 |
| `S1_EF_E2_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0997 | 0.2442 | 3.4064 | 0.0233 | 0.009 | 12.579 |
| `S1_EF_E2_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.099 | 0.2551 | 2.4622 | 0.0376 | 0.0335 | 11.706 |
| `S1_EF_E2_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0831 | 0.2502 | 2.5096 | 0.0303 | 0.0167 | 11.016 |
| `S1_EF_E3p_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.121 | 0.5492 | 3.5012 | 0.0462 | 0.0337 | 17.22 |
| `S1_EF_E3p_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1364 | 0.4481 | 3.2147 | 0.0777 | 0.0632 | 17.168 |
| `S1_EF_E3p_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1145 | 0.3317 | 2.2848 | 0.0526 | 0.0423 | 13.482 |
| `S1_EF_E3p_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1321 | 0.4907 | 2.3568 | 0.076 | 0.0805 | 12.629 |
| `S1_EF_E3m_G` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1046 | 0.4691 | 3.2166 | 0.0208 | 0.0169 | 17.046 |
| `S1_EF_E3m_K` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1488 | 0.4669 | 3.1893 | 0.0417 | 0.0381 | 17.103 |
| `S1_EF_E3m_H` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1059 | 0.6671 | 1.7397 | 0.0386 | 0.0213 | 13.379 |
| `S1_EF_E3m_S` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0915 | 0.3107 | 1.9887 | 0.0362 | 0.0358 | 12.802 |
| `S2_ET_A1_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0518 | 0.1273 | 5.0229 | 0.0017 | 0.0014 | 8.8785 |
| `S2_ET_A1_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0768 | 0.194 | 3.4162 | 0.0529 | 0.034 | 11.264 |
| `S2_ET_A1_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1352 | 0.4626 | 2.6145 | 0.0529 | 0.0494 | 14.828 |
| `S2_ET_A1_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1107 | 0.4823 | 3.1833 | 0.0291 | 0.0243 | 14.799 |
| `S2_ET_A2_E1` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0539 | 0.1373 | 4.5851 | 0.0042 | 0.0036 | 8.5467 |
| `S2_ET_A2_E2` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0596 | 0.1738 | 9.1136 | 0.0348 | 0.0288 | 9.7813 |
| `S2_ET_A2_E3p` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.0746 | 0.3518 | 2.6698 | 0.0254 | 0.0253 | 13.019 |
| `S2_ET_A2_E3m` | parameter | 10000 | 10 | 0.05 | 1000 | 5 | 21 | complete | 0.1052 | 0.4798 | 2.5474 | 0.0137 | 0.009 | 12.981 |
| `S2_ET_A3_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.069 | 0.1676 | 5.6084 | 0.0049 | 0.0038 | 9.8283 |
| `S2_ET_A3_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0966 | 0.2456 | 3.4605 | 0.0221 | 0.0146 | 13.226 |
| `S2_ET_A3_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1496 | 0.676 | 3.2849 | 0.0568 | 0.0411 | 17.997 |
| `S2_ET_A3_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1302 | 0.5387 | 3.2361 | 0.0366 | 0.0282 | 17.926 |
| `S2_ET_A4_E1` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0641 | 0.1751 | 4.2578 | 0.0095 | 0.0069 | 10.038 |
| `S2_ET_A4_E2` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0878 | 0.2296 | 15.379 | 0.0352 | 0.0262 | 12.199 |
| `S2_ET_A4_E3p` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1145 | 0.4997 | 2.8516 | 0.0303 | 0.0201 | 16.771 |
| `S2_ET_A4_E3m` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1257 | 0.535 | 3.0473 | 0.0309 | 0.0207 | 16.314 |
| `S2_ET_A5_E1` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.5119 | 0.8901 | 39.487 | 0.6697 | 0.3301 | 23.591 |
| `S2_ET_A5_E2` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 0.9793 | 1.5284 | 48.949 | 1.844 | 1.896 | 27.629 |
| `S2_ET_A5_E3p` | parameter | 10000 | 1 | 0.5 | 1000 | 5 | 21 | complete | 2.1829 | 3.3693 | 19.178 | 2.2105 | 1.8221 | 55.289 |
| `S2_ET_A5_E3m` | parameter | 10000 | 1 | 0.5 | 578 | 3 | 12 | micro half split | 1.1482 | 3.0947 | 14.143 | 2.1325 | 1.6475 | 49.618 |
| `S3_FT_P1_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1028 | 0.2833 | 4.0645 | 0.0345 | 0.0256 | 13.09 |
| `S3_FT_P1_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0966 | 0.2656 | 3.4626 | 0.0275 | 0.0162 | 13.065 |
| `S3_FT_P1_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1014 | 0.2361 | 2.6525 | 0.026 | 0.0195 | 12.261 |
| `S3_FT_P1_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0929 | 0.2017 | 2.3655 | 0.0343 | 0.0193 | 11.563 |
| `S3_FT_P2_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1054 | 0.2644 | 3.6067 | 0.029 | 0.0247 | 12.977 |
| `S3_FT_P2_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0907 | 0.2293 | 3.8142 | 0.0484 | 0.0206 | 12.999 |
| `S3_FT_P2_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.078 | 0.1981 | 2.8021 | 0.0241 | 0.0074 | 12.224 |
| `S3_FT_P2_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0536 | 0.1297 | 1.8602 | 0.0344 | 0.0186 | 11.547 |
| `S3_FT_P3_E2_G` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0824 | 0.2185 | 15.177 | 0.0597 | 0.0491 | 12.264 |
| `S3_FT_P3_E2_K` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0835 | 0.2297 | 15.554 | 0.037 | 0.0213 | 12.234 |
| `S3_FT_P3_E2_H` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.1211 | 0.2526 | 13.372 | 0.0813 | 0.0708 | 11.875 |
| `S3_FT_P3_E2_S` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0925 | 0.1686 | 11.208 | 0.0392 | 0.0347 | 11.365 |
| `S4_GAM_01_g075` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0779 | 0.1804 | 7.57 | 0.0045 | 0.0036 | 9.6917 |
| `S4_GAM_02_g085` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0807 | 0.2362 | 6.3198 | 0.0047 | 0.0036 | 9.7483 |
| `S4_GAM_03_g090` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0604 | 0.1526 | 5.6323 | 0.0016 | 0.0005 | 9.8116 |
| `S4_GAM_04_g092` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0626 | 0.1579 | 5.2785 | 0.0059 | 0.0046 | 9.844 |
| `S4_GAM_05_g0934` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0733 | 0.1744 | 5.1043 | 0.0074 | 0.006 | 9.888 |
| `S4_GAM_06_g095` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0613 | 0.1575 | 4.8592 | 0.0017 | 0.0013 | 9.946 |
| `S4_GAM_07_g0975` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0679 | 0.1782 | 4.6568 | 0.0064 | 0.0052 | 9.9943 |
| `S4_GAM_08_g0995` | parameter | 10000 | 10 | 0.3 | 1000 | 5 | 21 | complete | 0.0723 | 0.151 | 4.2587 | 0.0069 | 0.0055 | 10.048 |
| `S4_BAT_01_B1` | parameter | 10000 | 1 | 0.25 | 1000 | 5 | 21 | complete | 0.0941 | 0.3772 | 9.8572 | 0.0119 | 0.0093 | 13.962 |
| `S4_BAT_02_B2` | parameter | 10000 | 2 | 0.25 | 1000 | 5 | 21 | complete | 0.0841 | 0.3757 | 7.6768 | 0.0038 | 0.0023 | 9.9352 |
| `S4_BAT_03_B5` | parameter | 10000 | 5 | 0.25 | 1000 | 5 | 21 | complete | 0.0678 | 0.2603 | 5.4602 | 0.0073 | 0.006 | 10.058 |
| `S4_BAT_04_B10` | parameter | 10000 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.065 | 0.1613 | 4.5478 | 0.0067 | 0.005 | 9.4112 |
| `S4_BAT_05_B25` | parameter | 10000 | 25 | 0.25 | 1000 | 5 | 21 | complete | 0.0447 | 0.1278 | 4.3672 | 0.0017 | 0.001 | 6.7215 |
| `S4_BAT_06_B50` | parameter | 10000 | 50 | 0.25 | 1000 | 5 | 20 | complete | 0.0404 | 0.121 | 3.9977 | 0.0021 | 0.0012 | 4.7342 |
| `S5_DM_01_dm000` | parameter | 10000 | 10 | 0 | 1000 | 5 | 21 | complete | 0.0572 | 0.1346 | 4.5872 | 0.0031 | 0.0022 | 9.4609 |
| `S5_DM_02_dm010` | parameter | 10000 | 10 | 0.1 | 1000 | 5 | 21 | complete | 0.0735 | 0.1541 | 4.8235 | 0.0018 | 0.0009 | 9.4648 |
| `S5_DM_03_dm020` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0774 | 0.1751 | 4.7915 | 0.0022 | 0.0015 | 9.5251 |
| `S5_DM_04_dm035` | parameter | 10000 | 10 | 0.35 | 1000 | 5 | 21 | complete | 0.0634 | 0.1765 | 4.7073 | 0.0032 | 0.002 | 9.6286 |
| `S5_DM_05_dm050` | parameter | 10000 | 10 | 0.5 | 1000 | 5 | 21 | complete | 0.0651 | 0.1735 | 4.6958 | 0.0032 | 0.0022 | 9.8512 |
| `S5_DM_06_dm070` | parameter | 10000 | 10 | 0.7 | 1000 | 5 | 21 | complete | 0.0661 | 0.1709 | 4.6277 | 0.0023 | 0.0018 | 10.285 |
| `S5_DM_07_dm090` | parameter | 10000 | 10 | 0.9 | 1000 | 5 | 21 | complete | 0.076 | 0.2385 | 4.3325 | 0.0021 | 0.0011 | 10.847 |
| `S5_SIG_01_sp055` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0736 | 0.2168 | 4.4211 | 0.0071 | 0.0045 | 12.835 |
| `S5_SIG_02_sp070` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0646 | 0.1696 | 4.7977 | 0.0069 | 0.005 | 10.508 |
| `S5_SIG_03_sp085` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0661 | 0.1673 | 4.5535 | 0.0042 | 0.0034 | 9.1021 |
| `S5_SIG_04_sp100` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0521 | 0.1305 | 5.0044 | 0.0013 | 0.0009 | 8.297 |
| `S5_SIG_05_sp112_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0531 | 0.1439 | 4.8858 | 0.0028 | 0.0027 | 8.1214 |
| `S5_SIG_06_sp125_NarrowMu` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0519 | 0.1512 | 9.9646 | 0.0013 | 0.0015 | 8.7795 |
| `S5_SIG_07_sp138_NearSqrt2` | parameter | 10000 | 10 | 0.15 | 1000 | 5 | 21 | complete | 0.0968 | 0.277 | 87.899 | 0.0504 | 0.0448 | 11.93 |
| `S5_SIG_08_sp145_InnatePole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S5_SIG_09_sp160_DeepPole` | parameter | 10000 | 10 | 0.15 | 0 | 0 | 0 | innate pole | n/a | n/a | n/a | n/a | n/a | n/a |
| `S6_TS_01_ratio002` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0498 | 0.1236 | 5.0563 | 0.0003 | 0.0002 | 8.0586 |
| `S6_TS_02_ratio010` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0604 | 0.1432 | 4.9251 | 0.0022 | 0.0018 | 8.1788 |
| `S6_TS_03_ratio030` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0535 | 0.1335 | 4.7229 | 0.0032 | 0.0023 | 8.6766 |
| `S6_TS_04_ratio053` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0572 | 0.142 | 5.0885 | 0.0022 | 0.0013 | 9.4956 |
| `S6_TS_05_ratio100` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0764 | 0.1907 | 5.7029 | 0.0045 | 0.004 | 11.368 |
| `S6_TS_06_ratio200` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1166 | 0.3845 | 7.9508 | 0.0063 | 0.0052 | 15.324 |
| `S6_TS_07_ratio333` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1566 | 0.3542 | 9.3158 | 0.0077 | 0.0043 | 20.146 |
| `S6_LR_01_ew003` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0394 | 0.2159 | 3.326 | 0.0034 | 0.0023 | 5.6832 |
| `S6_LR_02_ew008` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0623 | 0.2214 | 4.1772 | 0.024 | 0.019 | 8.7767 |
| `S6_LR_03_ew016` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.079 | 0.2112 | 3.8335 | 0.0417 | 0.032 | 12.021 |
| `S6_LR_04_ew032` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0995 | 0.1974 | 4.059 | 0.1006 | 0.075 | 14.449 |
| `S6_LR_05_ew055` | parameter | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1729 | 0.2901 | 4.7978 | 0.1482 | 0.1156 | 16.081 |
| `S7_INF_01_N16` | field | 16 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.3474 | 1.7413 | 10.47 | 0.0261 | 0.0192 | 9.2315 |
| `S7_INF_02_N32` | field | 32 | 10 | 0.2 | 1000 | 5 | 21 | complete | 1.1966 | 1.5423 | 5.2907 | 0.0263 | 0.0208 | 9.21 |
| `S7_INF_03_N64` | field | 64 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.7869 | 1.0039 | 3.9302 | 0.014 | 0.0111 | 9.3631 |
| `S7_INF_04_N128` | field | 128 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.6293 | 0.8006 | 2.9463 | 0.0142 | 0.0115 | 9.4215 |
| `S7_INF_05_N512` | field | 512 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.308 | 0.4206 | 1.8504 | 0.0019 | 0.0014 | 9.4117 |
| `S7_INF_06_N2048` | field | 2048 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.1596 | 0.2234 | 1.6562 | 0.0022 | 0.0019 | 9.4028 |
| `S7_INF_07_N10000` | field | 10000 | 10 | 0.2 | 1000 | 5 | 21 | complete | 0.0759 | 0.1115 | 1.6195 | 0.0034 | 0.0026 | 9.4075 |
| `S7_RNK_01_E2_N8` | parameter | 8 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0912 | 0.2405 | 3.1221 | 0.0343 | 0.0245 | 12.22 |
| `S7_RNK_02_E2_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0816 | 0.2287 | 3.425 | 0.0391 | 0.0261 | 12.263 |
| `S7_RNK_03_E2_N32` | parameter | 32 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0792 | 0.2036 | 3.6313 | 0.0347 | 0.0202 | 12.397 |
| `S7_RNK_04_E2_N64` | parameter | 64 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0822 | 0.2344 | 3.5287 | 0.0714 | 0.053 | 12.411 |
| `S7_RNK_05_E2_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.081 | 0.2719 | 3.7702 | 0.0123 | 0.0102 | 12.464 |
| `S7_RNK_06_E3p_H_N16` | parameter | 16 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.1627 | 0.8538 | 2.2328 | 0.0514 | 0.044 | 14.137 |
| `S7_RNK_07_E3p_H_N128` | parameter | 128 | 10 | 0.25 | 1000 | 5 | 21 | complete | 0.0901 | 0.4778 | 2.0732 | 0.1131 | 0.0735 | 14.448 |
