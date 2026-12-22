Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {uTau}};
quadInv = (Transpose[uVec] . Inverse[Hmat] . uVec)[[1, 1]];
quadFormula = (Htt*uD^2 - 2*Hdt*uD*uTau + Hdd*uTau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadFormula]];
phaseLHS = Xhatw*(XwNext - Xw) - Xhatw*Driftw - Xhatw*Zetaw + Xhatpi*(XpiNext - Xpi) - Xhatpi*Driftpi - Xhatpi*Zetapi + Xhatmu*(XmuNext - Xmu) - Xhatmu*Driftmu - Xhatmu*Zetamu;
phaseRHS = Xhatw*(XwNext - (Xw + Driftw + Zetaw)) + Xhatpi*(XpiNext - (Xpi + Driftpi + Zetapi)) + Xhatmu*(XmuNext - (Xmu + Driftmu + Zetamu));
AssertZero["step08_langevin_phase_grouping", Expand[phaseLHS - phaseRHS]];
