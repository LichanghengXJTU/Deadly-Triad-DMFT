Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = Dot[Transpose[uVec], Inverse[Hmat], uVec][[1, 1]];
quadForm = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadForm]];
phaseLHS = Xhatw*(Xnextw - Xw) + Xhatpi*(Xnextpi - Xpi) + Xhatmu*(Xnextmu - Xmu) + Xhateta*(Xnexteta - Xeta) - Xhatw*driftw - Xhatpi*driftpi - Xhatmu*driftmu - Xhateta*drifteta - Xhatw*zetaw - Xhatpi*zetapi - Xhatmu*zetamu - Xhateta*zetaeta;
phaseRHS = Xhatw*(Xnextw - (Xw + driftw + zetaw)) + Xhatpi*(Xnextpi - (Xpi + driftpi + zetapi)) + Xhatmu*(Xnextmu - (Xmu + driftmu + zetamu)) + Xhateta*(Xnexteta - (Xeta + drifteta + zetaeta));
AssertZero["step08_langevin_phase_grouping", Expand[phaseLHS - phaseRHS]];
