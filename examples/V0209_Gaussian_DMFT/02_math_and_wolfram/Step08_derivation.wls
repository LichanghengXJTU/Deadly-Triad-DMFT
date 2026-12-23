Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = Dot[Transpose[uVec], Inverse[Hmat], uVec][[1, 1]];
quadEntry = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadEntry]];
LhsPhase = Xhatw*(XwNext - Xw) - Xhatw*Driftw - Xhatw*zetaW + Xhatpi*(XpiNext - Xpi) - Xhatpi*Driftpi - Xhatpi*zetaPi + Xhatmu*(XmuNext - Xmu) - Xhatmu*Driftmu - Xhatmu*zetaMu;
RhsPhase = Xhatw*(XwNext - (Xw + Driftw + zetaW)) + Xhatpi*(XpiNext - (Xpi + Driftpi + zetaPi)) + Xhatmu*(XmuNext - (Xmu + Driftmu + zetaMu));
AssertZero["step08_langevin_phase_grouping", Simplify[LhsPhase - RhsPhase]];
