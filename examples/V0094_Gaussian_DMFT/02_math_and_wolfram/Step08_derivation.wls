Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = Dot[Transpose[uVec], Inverse[Hmat], uVec][[1, 1]];
quadRhs = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadRhs]];
phaseLhs = Xhatw*(Xnextw - Xw) + Xhatpi*(Xnextpi - Xpi) + Xhatmu*(Xnextmu - Xmu) - Xhatw*bw - Xhatpi*bpi - Xhatmu*bmu - Xhatw*zetaw - Xhatpi*zetapi - Xhatmu*zetamu;
phaseRhs = Xhatw*(Xnextw - (Xw + bw + zetaw)) + Xhatpi*(Xnextpi - (Xpi + bpi + zetapi)) + Xhatmu*(Xnextmu - (Xmu + bmu + zetamu));
AssertZero["step08_langevin_phase_grouping", Simplify[phaseLhs - phaseRhs]];
