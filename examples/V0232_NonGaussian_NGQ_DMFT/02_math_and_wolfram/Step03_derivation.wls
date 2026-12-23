Jphi = Deltahat*wCur - (etaw/Bbatch)*Ftrace*rho*Delt*wHat;
Jphip = -gamma*Deltahat*wCur;
Jpsi = tauhat*(thpiCur - thmuCur) - (etapi/Bbatch)*fstar*rho*Delt*Ract*thpiHat/sigpi^2;
SfeatNGQ = Jphi*phiS + Jphip*phiSprime + Jpsi*psiS;
SkinNGQ = wHat*(wNext - wCur) + thpiHat*(thpiNext - (1 - etapi*lam)*thpiCur - etapi*lam*thmuCur) + thmuHat*(thmuNext - (1 - etamu)*thmuCur - etamu*thpiCur) + Fhat*(Fnext - inext - gamma*rho*Ftr) + Deltahat*(Delt - rS) + tauhat*(tauCur - bmuCur + bpiCur);
StotLHS = wHat*(wNext - wCur - (etaw/Bbatch)*Ftrace*rho*Delt*phiS) + thpiHat*(thpiNext - (1 - etapi*lam)*thpiCur - etapi*lam*thmuCur - (etapi/Bbatch)*fstar*rho*Delt*Ract*psiS/sigpi^2) + thmuHat*(thmuNext - (1 - etamu)*thmuCur - etamu*thpiCur) + Fhat*(Fnext - inext - gamma*rho*Ftr) + Deltahat*(Delt - rS - gamma*wCur*phiSprime + wCur*phiS) + tauhat*(tauCur - bmuCur + bpiCur + (thpiCur - thmuCur)*psiS);
AssertZero["ngq_step03_fourier_trace_split", Simplify[StotLHS - (SkinNGQ + SfeatNGQ)]];
