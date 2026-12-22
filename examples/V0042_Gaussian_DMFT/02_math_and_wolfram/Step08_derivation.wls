Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Dot[Transpose[uVec], Inverse[Hmat], uVec])[[1, 1]];
quadClosed = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadClosed]];
LHSphase = Xhatw*(Xnextw - Xw) - Xhatw*driftw - Xhatw*zetaw + Xhatpi*(Xnextpi - Xpi) - Xhatpi*driftpi - Xhatpi*zetapi + Xhatmu*(Xnextmu - Xmu) - Xhatmu*driftmu - Xhatmu*zetamu;
RHSphase = Xhatw*(Xnextw - (Xw + driftw + zetaw)) + Xhatpi*(Xnextpi - (Xpi + driftpi + zetapi)) + Xhatmu*(Xnextmu - (Xmu + driftmu + zetamu));
AssertZero["step08_langevin_phase_grouping", Expand[LHSphase - RHSphase]];
