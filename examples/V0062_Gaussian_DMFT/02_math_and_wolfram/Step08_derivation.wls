DeclarePositive["Hdd", "Htt"];
Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = Dot[Transpose[uVec], Inverse[Hmat], uVec][[1, 1]];
quadExplicit = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[Together[quadInv - quadExplicit]]];
lhsPhase = Xhatw*(wnext - wcur) + Xhatpi*(pinext - picur) + Xhatmu*(munext - mucur) + Xhateta*(etanext - etacur) - Xhatw*Driftw - Xhatpi*Driftpi - Xhatmu*Driftmu - Xhateta*Drifteta - Xhatw*zetaw - Xhatpi*zetapi - Xhatmu*zetamu - Xhateta*zetaeta;
rhsPhase = Xhatw*(wnext - (wcur + Driftw + zetaw)) + Xhatpi*(pinext - (picur + Driftpi + zetapi)) + Xhatmu*(munext - (mucur + Driftmu + zetamu)) + Xhateta*(etanext - (etacur + Drifteta + zetaeta));
AssertZero["step08_langevin_phase_grouping", Simplify[lhsPhase - rhsPhase]];
