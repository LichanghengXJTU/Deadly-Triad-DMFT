DeclarePositive["Hdd", "Htt"];
Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = Dot[Transpose[uVec], Inverse[Hmat], uVec][[1, 1]];
quadExplicit = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadExplicit]];
lhsphase = Xhatw*(Xwnext - Xw) - Xhatw*Driftw - Xhatw*zetaw + Xhatpi*(Xpinext - Xpi) - Xhatpi*Driftpi - Xhatpi*zetapi + Xhatmu*(Xmunext - Xmu) - Xhatmu*Driftmu - Xhatmu*zetamu + Xhateta*(Xetanext - Xeta) - Xhateta*Drifteta - Xhateta*zetaeta;
rhsphase = Xhatw*(Xwnext - (Xw + Driftw + zetaw)) + Xhatpi*(Xpinext - (Xpi + Driftpi + zetapi)) + Xhatmu*(Xmunext - (Xmu + Driftmu + zetamu)) + Xhateta*(Xetanext - (Xeta + Drifteta + zetaeta));
AssertZero["step08_langevin_phase_grouping", Expand[lhsphase - rhsphase]];
