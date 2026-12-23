Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {uTau}};
quadInv = (Transpose[uVec] . Inverse[Hmat] . uVec)[[1, 1]];
quadClosed = (Htt*uD^2 - 2*Hdt*uD*uTau + Hdd*uTau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadClosed]];
PhaseLHS = Xhatw*(Xnextw - Xw) + Xhatpi*(Xnextpi - Xpi) + Xhatmu*(Xnextmu - Xmu) - Xhatw*Driftw - Xhatpi*Driftpi - Xhatmu*Driftmu - Xhatw*Zetaw - Xhatpi*Zetapi - Xhatmu*Zetamu;
PhaseRHS = Xhatw*(Xnextw - (Xw + Driftw + Zetaw)) + Xhatpi*(Xnextpi - (Xpi + Driftpi + Zetapi)) + Xhatmu*(Xnextmu - (Xmu + Driftmu + Zetamu));
AssertZero["step08_langevin_phase_grouping", Simplify[PhaseLHS - PhaseRHS]];
