Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = Dot[Transpose[uVec], Inverse[Hmat], uVec][[1, 1]];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat]]];
LHSphase = Xhatw*(Xnextw - Xnw) - Xhatw*Driftw - Xhatw*zetaw + Xhatpi*(Xnextpi - Xnpi) - Xhatpi*Driftpi - Xhatpi*zetapi + Xhatmu*(Xnextmu - Xnmu) - Xhatmu*Driftmu - Xhatmu*zetaMu;
RHSphase = Xhatw*(Xnextw - (Xnw + Driftw + zetaw)) + Xhatpi*(Xnextpi - (Xnpi + Driftpi + zetapi)) + Xhatmu*(Xnextmu - (Xnmu + Driftmu + zetaMu));
AssertZero["step08_langevin_phase_grouping", Simplify[LHSphase - RHSphase]];
