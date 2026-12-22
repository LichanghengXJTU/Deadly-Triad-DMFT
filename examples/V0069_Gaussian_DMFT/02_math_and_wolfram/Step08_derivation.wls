Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Dot[Transpose[uVec], Inverse[Hmat], uVec])[[1, 1]];
quadExplicit = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadExplicit]];
phaseExpanded = Xhatw*(XwNext - Xwn) - Xhatw*Driftw - Xhatw*zetaw + Xhatpi*(XpiNext - Xpin) - Xhatpi*Driftpi - Xhatpi*zetapi + Xhatmu*(XmuNext - Xmun) - Xhatmu*Driftmu - Xhatmu*zetamu;
phaseGrouped = Xhatw*(XwNext - (Xwn + Driftw + zetaw)) + Xhatpi*(XpiNext - (Xpin + Driftpi + zetapi)) + Xhatmu*(XmuNext - (Xmun + Driftmu + zetamu));
AssertZero["step08_langevin_phase_grouping", Simplify[phaseExpanded - phaseGrouped]];
