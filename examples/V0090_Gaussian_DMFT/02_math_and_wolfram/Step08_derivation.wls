DeclarePositive["Hdd", "Htt"];
Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Transpose[uVec] . Inverse[Hmat] . uVec)[[1, 1]];
quadClosed = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadClosed]];
phaseSum = Xhatw*(XwNext - Xw) + Xhatpi*(XpiNext - Xpi) + Xhatmu*(XmuNext - Xmu) - Xhatw*Driftw - Xhatpi*Driftpi - Xhatmu*Driftmu - Xhatw*zetaW - Xhatpi*zetaPi - Xhatmu*zetaMu;
phaseGrouped = Xhatw*(XwNext - (Xw + Driftw + zetaW)) + Xhatpi*(XpiNext - (Xpi + Driftpi + zetaPi)) + Xhatmu*(XmuNext - (Xmu + Driftmu + zetaMu));
AssertZero["step08_langevin_phase_grouping", Expand[phaseSum - phaseGrouped]];
