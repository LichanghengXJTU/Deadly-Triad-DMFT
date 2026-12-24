Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Dot[Transpose[uVec], Inverse[Hmat], uVec])[[1, 1]];
quadExplicit = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadExplicit]];
phaseLHS = Xhatw*(Xnextw - Xw) - Xhatw*Drw - Xhatw*Zetaw + Xhatpi*(Xnextpi - Xpi) - Xhatpi*Drpi - Xhatpi*Zetapi + Xhatmu*(Xnextmu - Xmu) - Xhatmu*Drmu - Xhatmu*Zetamu + Xhateta*(Xnexteta - Xeta) - Xhateta*Dreta - Xhateta*Zetaeta;
phaseRHS = Xhatw*(Xnextw - (Xw + Drw + Zetaw)) + Xhatpi*(Xnextpi - (Xpi + Drpi + Zetapi)) + Xhatmu*(Xnextmu - (Xmu + Drmu + Zetamu)) + Xhateta*(Xnexteta - (Xeta + Dreta + Zetaeta));
AssertZero["step08_langevin_phase_grouping", Expand[phaseLHS - phaseRHS]];
