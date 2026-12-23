DeclarePositive["Bbatch", "Ndim", "Mdim", "sigpi", "gamma", "rho", "Delta", "Ract", "Fcur", "kzero", "inext", "rstep"];
StotLHS = wH*(wNext - wCur - etaw*kzero*rho*Delta*phiS/(Bbatch*Sqrt[Ndim])) + thetaH*(thetaNext - thetaC - etap*Fcur*rho*Delta*Ract*psiS/(Bbatch*Sqrt[Mdim]*sigpi^2)) + DeltaH*(Delta - rstep + (wCur*phiS - gamma*wCur*phiSp)/Sqrt[Ndim]) + tauH*(tauVar - bmu + bpi + (thetaPi - thetaMu)*psiS/Sqrt[Mdim]) + Fhat*(Fnext - inext - gamma*rho*Fcur) + stateH*(snext - spnext) + bHat*(bnext - cbcur);
SkinNGQ = wH*(wNext - wCur) + thetaH*(thetaNext - thetaC) + bHat*(bnext - cbcur) + DeltaH*(Delta - rstep) + tauH*(tauVar - bmu + bpi) + Fhat*(Fnext - inext - gamma*rho*Fcur) + stateH*(snext - spnext);
Jphi = (DeltaH*wCur - etaw*kzero*rho*Delta*wH/Bbatch)/Sqrt[Ndim];
JphiP = -gamma*DeltaH*wCur/Sqrt[Ndim];
Jpsi = (tauH*(thetaPi - thetaMu) - etap*Fcur*rho*Delta*Ract*thetaH/(Bbatch*sigpi^2))/Sqrt[Mdim];
SfeatNGQ = Jphi*phiS + JphiP*phiSp + Jpsi*psiS;
AssertZero["ngq_step03_fourier_trace_split", Expand[StotLHS - (SkinNGQ + SfeatNGQ)]];
