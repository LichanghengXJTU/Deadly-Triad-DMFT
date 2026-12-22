Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = Dot[Transpose[uVec], Inverse[Hmat], uVec];
quadInvElem = quadInv[[1, 1]];
quadExplicit = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInvElem - quadExplicit]];
phaseLHS = xhatw*(xwnext - xw) - xhatw*driftw - xhatw*zetaW + xhatpi*(xpinext - xpi) - xhatpi*driftpi - xhatpi*zetaPi + xhatmu*(xmunext - xmu) - xhatmu*driftmu - xhatmu*zetaMu;
phaseRHS = xhatw*(xwnext - (xw + driftw + zetaW)) + xhatpi*(xpinext - (xpi + driftpi + zetaPi)) + xhatmu*(xmunext - (xmu + driftmu + zetaMu));
AssertZero["step08_langevin_phase_grouping", Simplify[phaseLHS - phaseRHS]];
