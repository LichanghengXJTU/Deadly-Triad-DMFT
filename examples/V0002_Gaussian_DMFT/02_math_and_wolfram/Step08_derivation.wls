Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Transpose[uVec] . Inverse[Hmat] . uVec)[[1, 1]];
quadExplicit = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadExplicit]];
phaseLHS = xhatw*(xnextw - xw) + xhatpi*(xnextpi - xpi) + xhatmu*(xnextmu - xmu) - xhatw*driftw - xhatpi*driftpi - xhatmu*driftmu - xhatw*zetaw - xhatpi*zetapi - xhatmu*zetamu;
phaseRHS = xhatw*(xnextw - (xw + driftw + zetaw)) + xhatpi*(xnextpi - (xpi + driftpi + zetapi)) + xhatmu*(xnextmu - (xmu + driftmu + zetamu));
AssertZero["step08_langevin_phase_grouping", Expand[phaseLHS - phaseRHS]];
