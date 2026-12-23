DeclarePositive["Hdd", "Htt", "uD", "utau"];
Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Transpose[uVec] . Inverse[Hmat] . uVec)[[1, 1]];
quadClosed = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadClosed]];
phaseLHS = Xhatw*(Xnextw - Xw) - Xhatw*Driftw - Xhatw*Zetaw + Xhatpi*(Xnextpi - Xpi) - Xhatpi*Driftpi - Xhatpi*Zetapi + Xhatmu*(Xnextmu - Xmu) - Xhatmu*Driftmu - Xhatmu*Zetamu;
phaseRHS = Xhatw*(Xnextw - (Xw + Driftw + Zetaw)) + Xhatpi*(Xnextpi - (Xpi + Driftpi + Zetapi)) + Xhatmu*(Xnextmu - (Xmu + Driftmu + Zetamu));
AssertZero["step08_langevin_phase_grouping", Simplify[phaseLHS - phaseRHS]];
