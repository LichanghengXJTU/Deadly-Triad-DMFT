DeclarePositive["Hdd","Hdt","Htt","uD","utau","Xhatw","Xhatp","Xhatmu","Xnextw","Xnextp","Xnextmu","Xnw","Xnp","Xnmu","Driftw","Driftp","Driftmu","zetaw","zetap","zetamu"];
Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Transpose[uVec] . Inverse[Hmat] . uVec)[[1, 1]];
quadExplicit = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadExplicit]];
phaseLHS = (Xhatw*(Xnextw - Xnw) + Xhatp*(Xnextp - Xnp) + Xhatmu*(Xnextmu - Xnmu)) - (Xhatw*Driftw + Xhatp*Driftp + Xhatmu*Driftmu) - (Xhatw*zetaw + Xhatp*zetap + Xhatmu*zetamu);
phaseRHS = Xhatw*(Xnextw - (Xnw + Driftw + zetaw)) + Xhatp*(Xnextp - (Xnp + Driftp + zetap)) + Xhatmu*(Xnextmu - (Xnmu + Driftmu + zetamu));
AssertZero["step08_langevin_phase_grouping", Expand[phaseLHS - phaseRHS]];
