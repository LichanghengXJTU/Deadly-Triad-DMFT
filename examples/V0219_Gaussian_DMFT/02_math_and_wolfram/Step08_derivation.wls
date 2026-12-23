Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = Dot[Transpose[uVec], Inverse[Hmat], uVec][[1, 1]];
quadExplicit = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadExplicit]];
phaseExpanded = Xhatw*(Xnextw - Xcurw) - Xhatw*Driftw - Xhatw*zetaw + Xhatpi*(Xnextpi - Xcurpi) - Xhatpi*Driftpi - Xhatpi*zetapi + Xhatmu*(Xnextmu - Xcurmu) - Xhatmu*Driftmu - Xhatmu*zetamu + Xhateta*(Xnexteta - Xcurbeta) - Xhateta*Drifteta - Xhateta*zetaeta;
phaseGrouped = Xhatw*(Xnextw - (Xcurw + Driftw + zetaw)) + Xhatpi*(Xnextpi - (Xcurpi + Driftpi + zetapi)) + Xhatmu*(Xnextmu - (Xcurmu + Driftmu + zetamu)) + Xhateta*(Xnexteta - (Xcurbeta + Drifteta + zetaeta));
AssertZero["step08_langevin_phase_grouping", Simplify[phaseExpanded - phaseGrouped]];
