Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Dot[Transpose[uVec], Inverse[Hmat], uVec])[[1, 1]];
quadRef = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadRef]];
phaseLHS = (xhatw*(xNextw - xNw) + xhatpi*(xNextpi - xNpi) + xhatmu*(xNextmu - xNmu) + xhateta*(xNexteta - xNeta)) - (xhatw*driftw + xhatpi*driftpi + xhatmu*driftmu + xhateta*drifteta) - (xhatw*zetaw + xhatpi*zetapi + xhatmu*zetamu + xhateta*zetaeta);
phaseRHS = xhatw*(xNextw - (xNw + driftw + zetaw)) + xhatpi*(xNextpi - (xNpi + driftpi + zetapi)) + xhatmu*(xNextmu - (xNmu + driftmu + zetamu)) + xhateta*(xNexteta - (xNeta + drifteta + zetaeta));
AssertZero["step08_langevin_phase_grouping", Simplify[phaseLHS - phaseRHS]];
