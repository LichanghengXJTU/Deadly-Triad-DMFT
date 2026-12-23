Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Dot[Transpose[uVec], Inverse[Hmat], uVec])[[1, 1]];
quadInvExpanded = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadInvExpanded]];
lhsGroup = Xhatw*(Xnextw - Xw) + Xhatpi*(Xnextpi - Xpi) + Xhatmu*(Xnextmu - Xmu) + Xhateta*(Xnexteta - Xeta) - Xhatw*Driftw - Xhatpi*Driftpi - Xhatmu*Driftmu - Xhateta*Drifteta - Xhatw*Zetaw - Xhatpi*Zetapi - Xhatmu*Zetamu - Xhateta*Zetaeta;
rhsGroup = Xhatw*(Xnextw - (Xw + Driftw + Zetaw)) + Xhatpi*(Xnextpi - (Xpi + Driftpi + Zetapi)) + Xhatmu*(Xnextmu - (Xmu + Driftmu + Zetamu)) + Xhateta*(Xnexteta - (Xeta + Drifteta + Zetaeta));
AssertZero["step08_langevin_phase_grouping", Expand[lhsGroup - rhsGroup]];
