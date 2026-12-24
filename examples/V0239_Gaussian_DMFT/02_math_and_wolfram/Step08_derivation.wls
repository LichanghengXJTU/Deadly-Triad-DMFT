Hmat = {{Hdd, Hdt}, {Hdt, Htt}}; uVec = {{uD}, {utau}}; quadInv = Dot[Transpose[uVec], Inverse[Hmat], uVec][[1, 1]]; quadCof = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat]; AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadCof]]; phaseLHS = Xhatw*(Xnextw - Xw) + Xhatpi*(Xnextpi - Xpi) + Xhatmu*(Xnextmu - Xmu) + Xhateta*(Xnexteta - Xeta) - Xhatw*Driftw - Xhatpi*Driftpi - Xhatmu*Driftmu - Xhateta*Drifteta - Xhatw*zetaw - Xhatpi*zetapi - Xhatmu*zetamu - Xhateta*zetaeta; phaseRHS = Xhatw*(Xnextw - (Xw + Driftw + zetaw)) + Xhatpi*(Xnextpi - (Xpi + Driftpi + zetapi)) + Xhatmu*(Xnextmu - (Xmu + Driftmu + zetamu)) + Xhateta*(Xnexteta - (Xeta + Drifteta + zetaeta)); AssertZero["step08_langevin_phase_grouping", Simplify[phaseLHS - phaseRHS]];
fieldCov = {{vww,vwp,vwm},{vwp,vpp,vpm},{vwm,vpm,vmm}};
fieldMap = {{tdSlope,0,0},{0,-gapSlope,gapSlope}};
affineCov = Dot[fieldMap,fieldCov,Transpose[fieldMap]];
AssertZero["step08_gap_both_cross_terms", Expand[affineCov[[2,2]]-gapSlope^2*(vpp+vmm-2*vpm)]];
AssertZero["step08_cross_field", Expand[affineCov[[1,2]]-tdSlope*gapSlope*(vwm-vwp)]];
AssertZero["step08_batch_centered", Expand[(g1+g2)*(h1+h2)/4 - (g1*h1+g1*h2+g2*h1+g2*h2)/4]];
