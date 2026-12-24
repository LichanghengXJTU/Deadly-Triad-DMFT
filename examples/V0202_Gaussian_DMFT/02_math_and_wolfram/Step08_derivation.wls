Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = Dot[Transpose[uVec], Inverse[Hmat], uVec][[1, 1]];
quadDirect = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadDirect]];
(* Two support points for a conditional expectation. nextJA and nextJB
   select the successor's charge coordinate j. uA and uNextA denote
   the entries of Kpsi cEta evaluated at the current and successor states. *)
gEtaA = etaF*nextJA*(interestNextA + gammaVal*rhoA*(1+uA) - (1+uNextA));
gEtaB = etaF*nextJB*(interestNextB + gammaVal*rhoB*(1+uB) - (1+uNextB));
dEta = probA*gEtaA + (1-probA)*gEtaB;
Drifeta = dEta;
meanInterestJ = probA*nextJA*interestNextA + (1-probA)*nextJB*interestNextB;
meanRhoFieldJ = probA*nextJA*rhoA*(1+uA) + (1-probA)*nextJB*rhoB*(1+uB);
meanNextJ = probA*nextJA*(1+uNextA) + (1-probA)*nextJB*(1+uNextB);
etaRef = etaF*(meanInterestJ + gammaVal*meanRhoFieldJ - meanNextJ);
AssertZero["step08_eta_conditional_increment", Expand[Drifeta-etaRef]];
Zetamu = 0;
Lphase = Xhatw*(Xnextw - Xnw) + Xhatpi*(Xnextpi - Xnpi) + Xhatmu*(Xnextmu - Xnmu) + Xhateta*(Xnexteta - Xneta);
Dphase = Xhatw*Drifw + Xhatpi*Drifpi + Xhatmu*Drifmu + Xhateta*Drifeta;
Zphase = Xhatw*Zetaw + Xhatpi*Zetapi + Xhatmu*Zetamu + Xhateta*Zetaeta;
LHSphase = Lphase - Dphase - Zphase;
RHSphase = Xhatw*(Xnextw - (Xnw + Drifw + Zetaw)) + Xhatpi*(Xnextpi - (Xnpi + Drifpi + Zetapi)) + Xhatmu*(Xnextmu - (Xnmu + Drifmu + Zetamu)) + Xhateta*(Xnexteta - (Xneta + etaRef + Zetaeta));
AssertZero["step08_langevin_phase_grouping", Expand[LHSphase - RHSphase]];
fieldCov = {{vww,vwp,vwm},{vwp,vpp,vpm},{vwm,vpm,vmm}};
fieldMap = {{tdSlope,0,0},{0,-gapSlope,gapSlope}};
affineCov = Dot[fieldMap,fieldCov,Transpose[fieldMap]];
AssertZero["step08_gap_both_cross_terms", Expand[affineCov[[2,2]]-gapSlope^2*(vpp+vmm-2*vpm)]];
AssertZero["step08_cross_field", Expand[affineCov[[1,2]]-tdSlope*gapSlope*(vwm-vwp)]];
AssertZero["step08_batch_centered", Expand[(g1+g2)*(h1+h2)/4 - (g1*h1+g1*h2+g2*h1+g2*h2)/4]];
