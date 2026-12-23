Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Dot[Transpose[uVec], Inverse[Hmat], uVec])[[1, 1]];
quadClosed = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadClosed]];
phaseLHS = Xhatw*(Xnextw - Xnw) + Xhatpi*(Xnextpi - Xnpi) + Xhatmu*(Xnextmu - Xnmu) + Xhateta*(Xnexteta - Xneta) - Xhatw*Driftw - Xhatpi*Driftpi - Xhatmu*Driftmu - Xhateta*Drifteta - Xhatw*Zetaw - Xhatpi*Zetapi - Xhatmu*Zetamu - Xhateta*Zetaeta;
phaseRHS = Xhatw*(Xnextw - (Xnw + Driftw + Zetaw)) + Xhatpi*(Xnextpi - (Xnpi + Driftpi + Zetapi)) + Xhatmu*(Xnextmu - (Xnmu + Driftmu + Zetamu)) + Xhateta*(Xnexteta - (Xneta + Drifteta + Zetaeta));
AssertZero["step08_langevin_phase_grouping", Expand[phaseLHS - phaseRHS]];
