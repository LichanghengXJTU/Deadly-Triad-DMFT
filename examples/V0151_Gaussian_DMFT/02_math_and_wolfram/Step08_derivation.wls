DeclarePositive["Hdd", "Htt"];
Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = Dot[Transpose[uVec], Inverse[Hmat], uVec][[1, 1]];
quadExplicit = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadExplicit]];
lhsGroup = Xhatw*(Xnextw - Xw) + Xhatpi*(Xnextpi - Xpi) + Xhatmu*(Xnextmu - Xmu) - Xhatw*Driftw - Xhatpi*Driftpi - Xhatmu*Driftmu - Xhatw*zetaHSTw - Xhatpi*zetaHSTpi - Xhatmu*zetaHSTmu;
rhsGroup = Xhatw*(Xnextw - (Xw + Driftw + zetaHSTw)) + Xhatpi*(Xnextpi - (Xpi + Driftpi + zetaHSTpi)) + Xhatmu*(Xnextmu - (Xmu + Driftmu + zetaHSTmu));
AssertZero["step08_langevin_phase_grouping", Simplify[Expand[lhsGroup - rhsGroup]]];
