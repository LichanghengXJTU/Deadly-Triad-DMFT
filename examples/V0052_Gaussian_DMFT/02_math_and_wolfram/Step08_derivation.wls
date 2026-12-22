Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Dot[Dot[Transpose[uVec], Inverse[Hmat]], uVec])[[1, 1]];
quadExpected = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadExpected]];
lhsPhase = Xhatw*(Xnextw - Xw) - Xhatw*Driftw - Xhatw*zetaw + Xhatpi*(Xnextpi - Xpi) - Xhatpi*Driftpi - Xhatpi*zetapi + Xhatmu*(Xnextmu - Xmu) - Xhatmu*Driftmu - Xhatmu*zetamu;
rhsPhase = Xhatw*(Xnextw - (Xw + Driftw + zetaw)) + Xhatpi*(Xnextpi - (Xpi + Driftpi + zetapi)) + Xhatmu*(Xnextmu - (Xmu + Driftmu + zetamu));
AssertZero["step08_langevin_phase_grouping", Simplify[lhsPhase - rhsPhase]];
