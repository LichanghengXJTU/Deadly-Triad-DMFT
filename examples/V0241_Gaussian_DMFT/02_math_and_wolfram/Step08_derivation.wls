Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Transpose[uVec] . Inverse[Hmat] . uVec)[[1, 1]];
quadFormula = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadFormula]];
phaseLHS = Xhatw*(Xwnext - Xw) + Xhatpi*(Xpinext - Xpi) + Xhatmu*(Xmunext - Xmu) - Xhatw*Driftw - Xhatpi*Driftpi - Xhatmu*Driftmu - Xhatw*zetaw - Xhatpi*zetapi - Xhatmu*zetamu;
phaseRHS = Xhatw*(Xwnext - (Xw + Driftw + zetaw)) + Xhatpi*(Xpinext - (Xpi + Driftpi + zetapi)) + Xhatmu*(Xmunext - (Xmu + Driftmu + zetamu));
AssertZero["step08_langevin_phase_grouping", Expand[phaseLHS - phaseRHS]];
