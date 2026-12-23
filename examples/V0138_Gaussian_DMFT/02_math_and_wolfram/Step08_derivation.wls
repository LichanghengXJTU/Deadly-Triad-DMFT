DeclarePositive["Hdd", "Htt"];
Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = Dot[Transpose[uVec], Inverse[Hmat], uVec][[1, 1]];
quadDet = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadDet]];
lhsPhase = Xhatw*(XwNext - XwCur) + Xhatpi*(XpiNext - XpiCur) + Xhatmu*(XmuNext - XmuCur) - Xhatw*Driftw - Xhatpi*Driftpi - Xhatmu*Driftmu - Xhatw*zetaw - Xhatpi*zetapi - Xhatmu*zetamu;
rhsPhase = Xhatw*(XwNext - (XwCur + Driftw + zetaw)) + Xhatpi*(XpiNext - (XpiCur + Driftpi + zetapi)) + Xhatmu*(XmuNext - (XmuCur + Driftmu + zetamu));
AssertZero["step08_langevin_phase_grouping", Expand[lhsPhase - rhsPhase]];
