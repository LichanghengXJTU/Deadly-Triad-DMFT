Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Dot[Transpose[uVec], Inverse[Hmat], uVec])[[1, 1]];
quadRHS = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadRHS]];
phaseLHS = Xhatw*(Xnextw - Xnw) - Xhatw*Driftw - Xhatw*zetaw + Xhatpi*(Xnextpi - Xnpi) - Xhatpi*Driftpi - Xhatpi*zetapi + Xhatmu*(Xnextmu - Xnmu) - Xhatmu*Driftmu - Xhatmu*zetamu + Xhateta*(Xnexteta - Xneta) - Xhateta*Drifteta - Xhateta*zetaeta;
phaseRHS = Xhatw*(Xnextw - (Xnw + Driftw + zetaw)) + Xhatpi*(Xnextpi - (Xnpi + Driftpi + zetapi)) + Xhatmu*(Xnextmu - (Xnmu + Driftmu + zetamu)) + Xhateta*(Xnexteta - (Xneta + Drifteta + zetaeta));
AssertZero["step08_langevin_phase_grouping", Expand[phaseLHS - phaseRHS]];
