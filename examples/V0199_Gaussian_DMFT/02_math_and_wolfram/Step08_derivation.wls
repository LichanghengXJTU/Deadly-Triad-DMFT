Hmat = {{Hdd, Hdt}, {Hdt, Htt}}; uVec = {{uD}, {utau}}; quadInv = (Transpose[uVec] . Inverse[Hmat] . uVec)[[1, 1]]; quadDirect = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat]; AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadDirect]]; phaseLHS = Xhatw*(Xnextw - Xw) - Xhatw*Driftw - Xhatw*Zetaw + Xhatpi*(Xnextpi - Xpi) - Xhatpi*Driftpi - Xhatpi*Zetapi + Xhatmu*(Xnextmu - Xmu) - Xhatmu*Driftmu - Xhatmu*Zetamu; phaseRHS = Xhatw*(Xnextw - (Xw + Driftw + Zetaw)) + Xhatpi*(Xnextpi - (Xpi + Driftpi + Zetapi)) + Xhatmu*(Xnextmu - (Xmu + Driftmu + Zetamu)); AssertZero["step08_langevin_phase_grouping", Expand[phaseLHS - phaseRHS]];
fieldCov = {{vww,vwp,vwm},{vwp,vpp,vpm},{vwm,vpm,vmm}};
fieldMap = {{tdSlope,0,0},{0,-gapSlope,gapSlope}};
affineCov = Dot[fieldMap,fieldCov,Transpose[fieldMap]];
AssertZero["step08_gap_both_cross_terms", Expand[affineCov[[2,2]]-gapSlope^2*(vpp+vmm-2*vpm)]];
AssertZero["step08_cross_field", Expand[affineCov[[1,2]]-tdSlope*gapSlope*(vwm-vwp)]];
AssertZero["step08_batch_centered", Expand[(g1+g2)*(h1+h2)/4 - (g1*h1+g1*h2+g2*h1+g2*h2)/4]];
