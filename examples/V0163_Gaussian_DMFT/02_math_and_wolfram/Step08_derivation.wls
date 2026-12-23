Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Transpose[uVec] . Inverse[Hmat] . uVec)[[1, 1]];
quadExplicit = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadExplicit]];
PhaseExpanded = Xhatw*(XwNext - Xw) - Xhatw*Driftw - Xhatw*zetaw + Xhatpi*(XpiNext - Xpi) - Xhatpi*Driftpi - Xhatpi*zetapi + Xhatmu*(XmuNext - Xmu) - Xhatmu*Driftmu - Xhatmu*zetamu + Xhateta*(XetaNext - Xeta) - Xhateta*Drifteta - Xhateta*zetaeta;
PhaseGrouped = Xhatw*(XwNext - (Xw + Driftw + zetaw)) + Xhatpi*(XpiNext - (Xpi + Driftpi + zetapi)) + Xhatmu*(XmuNext - (Xmu + Driftmu + zetamu)) + Xhateta*(XetaNext - (Xeta + Drifteta + zetaeta));
AssertZero["step08_langevin_phase_grouping", Simplify[PhaseExpanded - PhaseGrouped]];
