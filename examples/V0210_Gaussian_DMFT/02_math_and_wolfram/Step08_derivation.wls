Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInvLHS = (Dot[Transpose[uVec], Inverse[Hmat], uVec])[[1, 1]];
quadInvRHS = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInvLHS - quadInvRHS]];
phaseLHS = (Xhw*(XwNext - Xw) - Xhw*Driftw - Xhw*zetaw) + (Xhpi*(XpiNext - Xpi) - Xhpi*Driftpi - Xhpi*zetapi) + (Xhmu*(XmuNext - Xmu) - Xhmu*Driftmu - Xhmu*zetamu) + (Xheta*(XetaNext - Xeta) - Xheta*Drifteta - Xheta*zetaeta);
phaseRHS = Xhw*(XwNext - (Xw + Driftw + zetaw)) + Xhpi*(XpiNext - (Xpi + Driftpi + zetapi)) + Xhmu*(XmuNext - (Xmu + Driftmu + zetamu)) + Xheta*(XetaNext - (Xeta + Drifteta + zetaeta));
AssertZero["step08_langevin_phase_grouping", Expand[phaseLHS - phaseRHS]];
