Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = Dot[Transpose[uVec], Inverse[Hmat], uVec][[1, 1]];
quadExplicit = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[Together[quadInv - quadExplicit]]];
Lphase = Xhatw*(Xnextw - Xnw) - Xhatw*Drw - Xhatw*zetaw + Xhatpi*(Xnextpi - Xnpi) - Xhatpi*Drpi - Xhatpi*zetapi + Xhatmu*(Xnextmu - Xnmu) - Xhatmu*Drmu - Xhatmu*zetamu + Xhateta*(Xnexteta - Xneta) - Xhateta*Dreta - Xhateta*zetaeta;
Rphase = Xhatw*(Xnextw - (Xnw + Drw + zetaw)) + Xhatpi*(Xnextpi - (Xnpi + Drpi + zetapi)) + Xhatmu*(Xnextmu - (Xnmu + Drmu + zetamu)) + Xhateta*(Xnexteta - (Xneta + Dreta + zetaeta));
AssertZero["step08_langevin_phase_grouping", Simplify[Lphase - Rphase]];
