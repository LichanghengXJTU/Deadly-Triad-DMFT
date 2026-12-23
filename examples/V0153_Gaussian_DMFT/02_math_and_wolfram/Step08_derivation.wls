quadH = {{Hdd, Hdt}, {Hdt, Htt}};
quadU = {{uD}, {utau}};
quadInv = Dot[Transpose[quadU], Inverse[quadH], quadU][[1, 1]];
quadExpected = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[quadH];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadExpected]];
phaseLHS = (Xhatw*(Xnextw - Xw) + Xhatpi*(Xnextpi - Xpi) + Xhatmu*(Xnextmu - Xmu) + Xhateta*(Xnexteta - Xeta)) - (Xhatw*Driftw + Xhatpi*Driftpi + Xhatmu*Driftmu + Xhateta*Drifteta) - (Xhatw*zetaw + Xhatpi*zetapi + Xhatmu*zetamu + Xhateta*zetaeta);
phaseRHS = Xhatw*(Xnextw - (Xw + Driftw + zetaw)) + Xhatpi*(Xnextpi - (Xpi + Driftpi + zetapi)) + Xhatmu*(Xnextmu - (Xmu + Driftmu + zetamu)) + Xhateta*(Xnexteta - (Xeta + Drifteta + zetaeta));
AssertZero["step08_langevin_phase_grouping", Expand[phaseLHS - phaseRHS]];
