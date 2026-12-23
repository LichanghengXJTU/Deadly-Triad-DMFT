Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Dot[Transpose[uVec], Inverse[Hmat], uVec])[[1, 1]];
quadAlt = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadAlt]];
phaseLHS = Xhw*(Xnextw - Xnw) + Xhpi*(Xnextpi - Xnpi) + Xhmu*(Xnextmu - Xnmu) - Xhw*Driftw - Xhpi*Driftpi - Xhmu*Driftmu - Xhw*zetaw - Xhpi*zetapi - Xhmu*zetamu;
phaseRHS = Xhw*(Xnextw - (Xnw + Driftw + zetaw)) + Xhpi*(Xnextpi - (Xnpi + Driftpi + zetapi)) + Xhmu*(Xnextmu - (Xnmu + Driftmu + zetamu));
AssertZero["step08_langevin_phase_grouping", Simplify[phaseLHS - phaseRHS]];
