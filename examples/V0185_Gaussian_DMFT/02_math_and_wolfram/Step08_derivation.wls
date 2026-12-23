Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = Dot[Transpose[uVec], Dot[Inverse[Hmat], uVec]][[1, 1]];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat]]];
LHSphase = Xhatw*(Xnextw - Xw) - Xhatw*Driftw - Xhatw*zetaw + Xhatpi*(Xnextpi - Xpi) - Xhatpi*Driftpi - Xhatpi*zetapi + Xhatmu*(Xnextmu - Xmu) - Xhatmu*Driftmu - Xhatmu*zetamu;
RHSphase = Xhatw*(Xnextw - (Xw + Driftw + zetaw)) + Xhatpi*(Xnextpi - (Xpi + Driftpi + zetapi)) + Xhatmu*(Xnextmu - (Xmu + Driftmu + zetamu));
AssertZero["step08_langevin_phase_grouping", Simplify[LHSphase - RHSphase]];
