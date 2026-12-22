Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Dot[Transpose[uVec], Inverse[Hmat], uVec])[[1, 1]];
quadExpected = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadExpected]];
LHSphase = Xhatw*(Xnextw - Xw) - Xhatw*Driftw - Xhatw*Zetaw + Xhatpi*(Xnextpi - Xpi) - Xhatpi*Driftpi - Xhatpi*Zetapi + Xhatmu*(Xnextmu - Xmu) - Xhatmu*Driftmu - Xhatmu*Zetamu + Xhateta*(Xnexteta - Xeta) - Xhateta*Drifteta - Xhateta*Zetaeta;
RHSphase = Xhatw*(Xnextw - (Xw + Driftw + Zetaw)) + Xhatpi*(Xnextpi - (Xpi + Driftpi + Zetapi)) + Xhatmu*(Xnextmu - (Xmu + Driftmu + Zetamu)) + Xhateta*(Xnexteta - (Xeta + Drifteta + Zetaeta));
AssertZero["step08_langevin_phase_grouping", Simplify[LHSphase - RHSphase]];
