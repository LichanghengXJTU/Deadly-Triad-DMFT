Jphi = Deltahat*wcur - etaW*Fcur*rho*Deltacur*What/Bbatch;
Jphip = -gamma*Deltahat*wcur;
Jpsi = -etapi*Fcur*rho*Deltacur*Ract*thetahatpi/(Bbatch*sigpi2);
Kpsi = mhatpi*thetaPi + mhatmu*thetaMu;
StotLHS = FresetHat*(Ffirst - i0) + Fhat*(Fnext - inext - gamma*rho*Fcur) + Deltahat*(Deltacur - reward - gamma*wcur*phip/sqN + wcur*phi/sqN) + tauhat*(taucur - mmucur + mpicur) + mhatpi*(mpicur - bpi - thetaPi*psi/sqM) + mhatmu*(mmucur - bmu - thetaMu*psi/sqM) + What*(wnext - wprev - etaW*Fcur*rho*Deltacur*phi/(Bbatch*sqN)) + thetahatpi*(thetaPinext - (1 - etapilam)*thetaPi - etapilam*thetaMu - etapi*Fcur*rho*Deltacur*Ract*psi/(Bbatch*sqM*sigpi2)) + thetahatmu*(thetaMunext - etaMu*thetaPi - (1 - etaMu)*thetaMu) + bhatpi*(bpiNext - (1 - etapilam)*bpi - etapilam*bmu) + bhatmu*(bmuNext - etaMu*bpi - (1 - etaMu)*bmu);
SkinNGQ = FresetHat*(Ffirst - i0) + Fhat*(Fnext - inext - gamma*rho*Fcur) + Deltahat*(Deltacur - reward) + tauhat*(taucur - mmucur + mpicur) + mhatpi*(mpicur - bpi) + mhatmu*(mmucur - bmu) + What*(wnext - wprev) + thetahatpi*(thetaPinext - (1 - etapilam)*thetaPi - etapilam*thetaMu) + thetahatmu*(thetaMunext - etaMu*thetaPi - (1 - etaMu)*thetaMu) + bhatpi*(bpiNext - (1 - etapilam)*bpi - etapilam*bmu) + bhatmu*(bmuNext - etaMu*bpi - (1 - etaMu)*bmu);
SfeatNGQ = (Jphi*phi + Jphip*phip)/sqN + Jpsi*psi/sqM - Kpsi*psi/sqM;
AssertZero["ngq_step03_fourier_trace_split", Expand[StotLHS - (SkinNGQ + SfeatNGQ)]];
