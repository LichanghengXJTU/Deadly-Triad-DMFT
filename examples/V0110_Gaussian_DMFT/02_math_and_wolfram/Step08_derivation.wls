Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Dot[Transpose[uVec], Inverse[Hmat], uVec])[[1, 1]];
quadScalar = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadScalar]];
groupLHS = Xhatw*(Xnextw - Xw) + Xhatpi*(Xnextpi - Xpi) + Xhatmu*(Xnextmu - Xmu) - Xhatw*Driftw - Xhatpi*Driftpi - Xhatmu*Driftmu - Xhatw*zetaW - Xhatpi*zetaPi - Xhatmu*zetaMu;
groupRHS = Xhatw*(Xnextw - (Xw + Driftw + zetaW)) + Xhatpi*(Xnextpi - (Xpi + Driftpi + zetaPi)) + Xhatmu*(Xnextmu - (Xmu + Driftmu + zetaMu));
AssertZero["step08_langevin_phase_grouping", Simplify[groupLHS - groupRHS]];
