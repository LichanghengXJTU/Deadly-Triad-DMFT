Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Dot[Transpose[uVec], Inverse[Hmat], uVec])[[1, 1]];
quadInvExplicit = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadInvExplicit]];
lhsGroup = Xhatw*(XwNext - Xw) - Xhatw*DrW - Xhatw*zetaW + Xhatpi*(XpiNext - Xpi) - Xhatpi*DrPi - Xhatpi*zetapi + Xhatmu*(XmuNext - Xmu) - Xhatmu*DrMu - Xhatmu*zetamu + Xhateta*(XetaNext - Xeta) - Xhateta*DrEta - Xhateta*zetaeta;
rhsGroup = Xhatw*(XwNext - (Xw + DrW + zetaW)) + Xhatpi*(XpiNext - (Xpi + DrPi + zetapi)) + Xhatmu*(XmuNext - (Xmu + DrMu + zetamu)) + Xhateta*(XetaNext - (Xeta + DrEta + zetaeta));
AssertZero["step08_langevin_phase_grouping", Expand[lhsGroup - rhsGroup]];
