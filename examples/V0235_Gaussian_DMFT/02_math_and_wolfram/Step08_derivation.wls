Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Dot[Dot[Transpose[uVec], Inverse[Hmat]], uVec])[[1, 1]];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat]]];
phaseLHS = Xhatw*(XwNext - Xw) + Xhatpi*(XpiNext - Xpi) + Xhatmu*(XmuNext - Xmu) + Xhateta*(XetaNext - Xeta) - Xhatw*Driftw - Xhatpi*Driftpi - Xhatmu*Driftmu - Xhateta*Drifteta - Xhatw*Zetaw - Xhatpi*Zetapi - Xhatmu*Zetamu - Xhateta*Zetaeta;
phaseRHS = Xhatw*(XwNext - (Xw + Driftw + Zetaw)) + Xhatpi*(XpiNext - (Xpi + Driftpi + Zetapi)) + Xhatmu*(XmuNext - (Xmu + Driftmu + Zetamu)) + Xhateta*(XetaNext - (Xeta + Drifteta + Zetaeta));
AssertZero["step08_langevin_phase_grouping", Simplify[phaseLHS - phaseRHS]];
