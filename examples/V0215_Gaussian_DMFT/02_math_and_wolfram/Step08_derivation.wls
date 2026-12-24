Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Transpose[uVec] . Inverse[Hmat] . uVec)[[1, 1]];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat]]];
PhLHS = Xhatw*(Xnextw - Xnw) - Xhatw*Driftw - Xhatw*zetaw + Xhatpi*(Xnextpi - Xnpi) - Xhatpi*Driftpi - Xhatpi*zetapi + Xhatmu*(Xnextmu - Xnmu) - Xhatmu*Driftmu - Xhatmu*zetamu + Xhatbpi*(Xnextbpi - Xnbpi) - Xhatbpi*Driftbpi - Xhatbpi*zetabpi + Xhatbmu*(Xnextbmu - Xnbmu) - Xhatbmu*Driftbmu - Xhatbmu*zetabmu;
PhRHS = Xhatw*(Xnextw - (Xnw + Driftw + zetaw)) + Xhatpi*(Xnextpi - (Xnpi + Driftpi + zetapi)) + Xhatmu*(Xnextmu - (Xnmu + Driftmu + zetamu)) + Xhatbpi*(Xnextbpi - (Xnbpi + Driftbpi + zetabpi)) + Xhatbmu*(Xnextbmu - (Xnbmu + Driftbmu + zetabmu));
AssertZero["step08_langevin_phase_grouping", Expand[PhLHS - PhRHS]];
