Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
InvProd = Dot[Transpose[uVec], Inverse[Hmat], uVec];
quadInv = InvProd[[1, 1]];
quadRhs = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadRhs]];
PhaseLHS = Xhatw*(Xnextw - Xnw) + Xhatpi*(Xnextpi - Xnpi) + Xhatmu*(Xnextmu - Xnmu) + Xhateta*(Xnexteta - Xneta) - (Xhatw*Driftw + Xhatpi*Driftpi + Xhatmu*Driftmu + Xhateta*Drifteta) - (Xhatw*zetaw + Xhatpi*zetapi + Xhatmu*zetamu + Xhateta*zetaeta);
PhaseRHS = Xhatw*(Xnextw - (Xnw + Driftw + zetaw)) + Xhatpi*(Xnextpi - (Xnpi + Driftpi + zetapi)) + Xhatmu*(Xnextmu - (Xnmu + Driftmu + zetamu)) + Xhateta*(Xnexteta - (Xneta + Drifteta + zetaeta));
AssertZero["step08_langevin_phase_grouping", Expand[PhaseLHS - PhaseRHS]];
