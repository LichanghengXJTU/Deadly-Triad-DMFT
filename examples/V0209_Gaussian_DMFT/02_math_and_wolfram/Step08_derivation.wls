Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Dot[Transpose[uVec], Inverse[Hmat], uVec])[[1, 1]];
quadExpl = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadExpl]];
LHSphase = Xhatw*(Xnextw - Xnw) - Xhatw*Driftw - Xhatw*zetaw + Xhatp*(Xnextp - Xnp) - Xhatp*Driftp - Xhatp*zetap + Xhatm*(Xnextm - Xnm) - Xhatm*Driftm - Xhatm*zetam;
RHSphase = Xhatw*(Xnextw - (Xnw + Driftw + zetaw)) + Xhatp*(Xnextp - (Xnp + Driftp + zetap)) + Xhatm*(Xnextm - (Xnm + Driftm + zetam));
AssertZero["step08_langevin_phase_grouping", Expand[LHSphase - RHSphase]];
