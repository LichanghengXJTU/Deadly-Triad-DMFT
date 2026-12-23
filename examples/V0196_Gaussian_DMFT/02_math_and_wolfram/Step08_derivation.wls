Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = Dot[Transpose[uVec], Inverse[Hmat], uVec][[1, 1]];
quadTarget = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadTarget]];
phaseDelta = Xhatw*(Xnextw - Xw) + Xhatp*(Xnextp - Xp) + Xhatm*(Xnextm - Xm) + Xhate*(Xnexte - Xe) - (Xhatw*Driftw + Xhatp*Driftp + Xhatm*Driftm + Xhate*Drifte) - (Xhatw*zetaw + Xhatp*zetap + Xhatm*zetam + Xhate*zetae);
phaseConstraint = Xhatw*(Xnextw - (Xw + Driftw + zetaw)) + Xhatp*(Xnextp - (Xp + Driftp + zetap)) + Xhatm*(Xnextm - (Xm + Driftm + zetam)) + Xhate*(Xnexte - (Xe + Drifte + zetae));
AssertZero["step08_langevin_phase_grouping", Simplify[phaseDelta - phaseConstraint]];
