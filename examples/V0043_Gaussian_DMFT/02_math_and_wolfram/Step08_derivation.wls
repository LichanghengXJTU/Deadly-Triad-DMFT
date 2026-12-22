Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = Dot[Transpose[uVec], Inverse[Hmat], uVec][[1, 1]];
quadExplicit = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadExplicit]];
phaseLHS = xhw*(xwnext - xw) - xhw*drw - xhw*zw + xhpi*(xpnext - xpi) - xhpi*drpi - xhpi*zpi + xhmu*(xmnext - xmu) - xhmu*drmu - xhmu*zmu;
phaseRHS = xhw*(xwnext - (xw + drw + zw)) + xhpi*(xpnext - (xpi + drpi + zpi)) + xhmu*(xmnext - (xmu + drmu + zmu));
AssertZero["step08_langevin_phase_grouping", Simplify[phaseLHS - phaseRHS]];
