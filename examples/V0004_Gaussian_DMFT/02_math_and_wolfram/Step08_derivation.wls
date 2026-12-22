Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Transpose[uVec] . Inverse[Hmat] . uVec)[[1, 1]];
quadDirect = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadDirect]];
LHS = Xhatw*(Xnextw - Xnw) + Xhatp*(Xnextp - Xnp) + Xhatm*(Xnextm - Xnm) + Xhate*(Xnexte - Xne) - (Xhatw*Driftw + Xhatp*Driftp + Xhatm*Driftm + Xhate*Drifte) - (Xhatw*zetaw + Xhatp*zetap + Xhatm*zetam + Xhate*zetae);
RHS = Xhatw*(Xnextw - (Xnw + Driftw + zetaw)) + Xhatp*(Xnextp - (Xnp + Driftp + zetap)) + Xhatm*(Xnextm - (Xnm + Driftm + zetam)) + Xhate*(Xnexte - (Xne + Drifte + zetae));
AssertZero["step08_langevin_phase_grouping", Expand[LHS - RHS]];
