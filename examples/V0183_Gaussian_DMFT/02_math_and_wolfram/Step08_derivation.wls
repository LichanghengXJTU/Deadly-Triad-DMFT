Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Transpose[uVec] . Inverse[Hmat] . uVec)[[1, 1]];
rhsQuad = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - rhsQuad]];
phaseLHS = Xhatw*(XwNext - Xw) + Xhatpi*(XpiNext - Xpi) + Xhatmu*(XmuNext - Xmu) + Xhateta*(XetaNext - Xeta) - Xhatw*Driftw - Xhatpi*Driftpi - Xhatmu*Driftmu - Xhateta*Drifteta - Xhatw*zetaw - Xhatpi*zetapi - Xhatmu*zetamu - Xhateta*zetaeta;
phaseRHS = Xhatw*(XwNext - (Xw + Driftw + zetaw)) + Xhatpi*(XpiNext - (Xpi + Driftpi + zetapi)) + Xhatmu*(XmuNext - (Xmu + Driftmu + zetamu)) + Xhateta*(XetaNext - (Xeta + Drifteta + zetaeta));
AssertZero["step08_langevin_phase_grouping", Expand[phaseLHS - phaseRHS]];
