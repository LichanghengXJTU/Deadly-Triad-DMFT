Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Dot[Transpose[uVec], Inverse[Hmat], uVec])[[1, 1]];
quadExpected = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[Together[quadInv - quadExpected]]];
phaseLHS = Xhatw*(Xnextw - Xnw) + Xhatp*(Xnextp - Xnp) + Xhatm*(Xnextm - Xnm) + Xhateta*(Xnexteta - Xneta) - Xhatw*Driftw - Xhatp*Driftp - Xhatm*Driftm - Xhateta*Drifteta - Xhatw*zetaw - Xhatp*zetap - Xhatm*zetam - Xhateta*zetaeta;
phaseRHS = Xhatw*(Xnextw - (Xnw + Driftw + zetaw)) + Xhatp*(Xnextp - (Xnp + Driftp + zetap)) + Xhatm*(Xnextm - (Xnm + Driftm + zetam)) + Xhateta*(Xnexteta - (Xneta + Drifteta + zetaeta));
AssertZero["step08_langevin_phase_grouping", Expand[phaseLHS - phaseRHS]];
