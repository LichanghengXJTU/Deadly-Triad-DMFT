Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Transpose[uVec] . Inverse[Hmat] . uVec)[[1, 1]];
quadExp = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadExp]];
phaseLHS = Xhatw*(XwNext - Xw) - Xhatw*Dw - Xhatw*zetaW + Xhatpi*(XpiNext - Xpi) - Xhatpi*Dpi - Xhatpi*zetaPi + Xhatmu*(XmuNext - Xmu) - Xhatmu*Dmu - Xhatmu*zetaMu + Xhateta*(XetaNext - Xeta) - Xhateta*Deta - Xhateta*zetaEta;
phaseRHS = Xhatw*(XwNext - (Xw + Dw + zetaW)) + Xhatpi*(XpiNext - (Xpi + Dpi + zetaPi)) + Xhatmu*(XmuNext - (Xmu + Dmu + zetaMu)) + Xhateta*(XetaNext - (Xeta + Deta + zetaEta));
AssertZero["step08_langevin_phase_grouping", Expand[phaseLHS - phaseRHS]];
