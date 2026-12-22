Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = Dot[Transpose[uVec], Inverse[Hmat], uVec][[1, 1]];
quadExplicit = Expand[(Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat]];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadExplicit]];
phaseRaw = Xhatw*(Xnextw - Xw) + Xhatpi*(Xnextpi - Xpi) + Xhatmu*(Xnextmu - Xmu) - Xhatw*Driftw - Xhatpi*Driftpi - Xhatmu*Driftmu - Xhatw*zetaw - Xhatpi*zetapi - Xhatmu*zetamu;
phaseGrouped = Xhatw*(Xnextw - (Xw + Driftw + zetaw)) + Xhatpi*(Xnextpi - (Xpi + Driftpi + zetapi)) + Xhatmu*(Xnextmu - (Xmu + Driftmu + zetamu));
AssertZero["step08_langevin_phase_grouping", Simplify[phaseRaw - phaseGrouped]];
