SqrtN = Sqrt[Ndim];
SqrtM = Sqrt[Mdim];
StotLHS = what*(wnext - wcur - etaW/Bbatch*Ftr*rho*Deltav*phiS/SqrtN) + hattp*(tpnext - (1 - etaP*lam)*tpcur - etaP*lam*tmcur - etaP/Bbatch*kzero*rho*Deltav*Ract/sigpi^2*psiS/SqrtM) + hattm*(tmnext - etaM*tpcur - (1 - etaM)*tmcur) + tauhat*(tauval - bmu + bpi - (tmcur - tpcur)*psiS/SqrtM) + DeltaHat*(Deltav - reward - gamma*wcur*phiSp/SqrtN + wcur*phiS/SqrtN) + Fhat0*(Freset - iinit) + Fhat*(Fnext - inext - gamma*rho*Ftr);
Jphi = DeltaHat*wcur - etaW/Bbatch*Ftr*rho*Deltav*what;
Jphip = -gamma*DeltaHat*wcur;
Jpsi = tauhat*(tpcur - tmcur) - etaP/Bbatch*kzero*rho*Deltav*Ract/sigpi^2*hattp;
SfeatNGQ = (Jphi*phiS + Jphip*phiSp)/SqrtN + Jpsi*psiS/SqrtM;
SkinNGQ = what*(wnext - wcur) + hattp*(tpnext - (1 - etaP*lam)*tpcur - etaP*lam*tmcur) + hattm*(tmnext - etaM*tpcur - (1 - etaM)*tmcur) + tauhat*(tauval - bmu + bpi) + DeltaHat*(Deltav - reward) + Fhat0*(Freset - iinit) + Fhat*(Fnext - inext - gamma*rho*Ftr);
AssertZero["ngq_step03_fourier_trace_split", Simplify[StotLHS - (SkinNGQ + SfeatNGQ)]];
