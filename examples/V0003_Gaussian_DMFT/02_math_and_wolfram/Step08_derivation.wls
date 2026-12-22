Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = Dot[Transpose[uVec], Inverse[Hmat], uVec][[1, 1]];
quadClosed = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadClosed]];
phaseLeft = Xhatw*(Xnextw - Xnw) - Xhatw*Driftw - Xhatw*zetaw + Xhatpi*(Xnextpi - Xnpi) - Xhatpi*Driftpi - Xhatpi*zetapi + Xhatmu*(Xnextmu - Xnmu) - Xhatmu*Driftmu - Xhatmu*zetamu;
phaseRight = Xhatw*(Xnextw - (Xnw + Driftw + zetaw)) + Xhatpi*(Xnextpi - (Xnpi + Driftpi + zetapi)) + Xhatmu*(Xnextmu - (Xnmu + Driftmu + zetamu));
AssertZero["step08_langevin_phase_grouping", Simplify[phaseLeft - phaseRight]];
