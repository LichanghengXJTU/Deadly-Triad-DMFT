Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = Dot[Transpose[uVec], Inverse[Hmat], uVec][[1, 1]];
quadClosed = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadClosed]];
phaseExpanded = Xhatw*(XwNext - Xw) + Xhatpi*(XpiNext - Xpi) + Xhatmu*(XmuNext - Xmu) - Xhatw*Driftw - Xhatpi*Driftpi - Xhatmu*Driftmu - Xhatw*Zetaw - Xhatpi*Zetapi - Xhatmu*Zetamu;
phaseGrouped = Xhatw*(XwNext - (Xw + Driftw + Zetaw)) + Xhatpi*(XpiNext - (Xpi + Driftpi + Zetapi)) + Xhatmu*(XmuNext - (Xmu + Driftmu + Zetamu));
AssertZero["step08_langevin_phase_grouping", Expand[phaseExpanded - phaseGrouped]];
