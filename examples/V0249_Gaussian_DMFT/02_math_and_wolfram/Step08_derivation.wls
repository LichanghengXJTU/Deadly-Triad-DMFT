DeclarePositive["Hdd", "Htt"];
Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = Dot[Transpose[uVec], Inverse[Hmat], uVec][[1, 1]];
quadClosed = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", FullSimplify[quadInv - quadClosed]];
lhsPhase = Xhatw*(Xnextw - Xw) - Xhatw*Driftw - Xhatw*zetaW + Xhatpi*(Xnextpi - Xpi) - Xhatpi*Driftpi - Xhatpi*zetaPi + Xhatmu*(Xnextmu - Xmu) - Xhatmu*Driftmu - Xhatmu*zetaMu + Xhateta*(Xnexteta - Xeta) - Xhateta*Drifteta - Xhateta*zetaEta;
rhsPhase = Xhatw*(Xnextw - (Xw + Driftw + zetaW)) + Xhatpi*(Xnextpi - (Xpi + Driftpi + zetaPi)) + Xhatmu*(Xnextmu - (Xmu + Driftmu + zetaMu)) + Xhateta*(Xnexteta - (Xeta + Drifteta + zetaEta));
AssertZero["step08_langevin_phase_grouping", Simplify[lhsPhase - rhsPhase]];
