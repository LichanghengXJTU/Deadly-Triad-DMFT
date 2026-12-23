Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {uTau}};
quadInv = Dot[Transpose[uVec], Inverse[Hmat], uVec][[1, 1]];
quadClosed = (Htt*uD^2 - 2*Hdt*uD*uTau + Hdd*uTau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[Together[quadInv - quadClosed]]];
phaseA = Xhatw*(Xnextw - Xw) + Xhatpi*(Xnextpi - Xpi) + Xhatmu*(Xnextmu - Xmu) + Xhateta*(Xnexteta - Xeta) - (Xhatw*Driftw + Xhatpi*Driftpi + Xhatmu*Driftmu + Xhateta*Drifteta) - (Xhatw*zetaW + Xhatpi*zetaPi + Xhatmu*zetaMu + Xhateta*zetaEta);
phaseGrouped = Xhatw*(Xnextw - (Xw + Driftw + zetaW)) + Xhatpi*(Xnextpi - (Xpi + Driftpi + zetaPi)) + Xhatmu*(Xnextmu - (Xmu + Driftmu + zetaMu)) + Xhateta*(Xnexteta - (Xeta + Drifteta + zetaEta));
AssertZero["step08_langevin_phase_grouping", Expand[phaseA - phaseGrouped]];
