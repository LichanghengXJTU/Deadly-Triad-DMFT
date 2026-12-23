StotLHS = Fhat*(Fnext - inext - gam*rho*Ftr) + tauhat*(tau - (bmu + thetaMu*psi/sqM) + (bpi + thetaPi*psi/sqM)) + Dhat*(Delt - rew - gam*w*phip/sqN + w*phi/sqN) + what*(wnext - w - etaW/Bbatch*fstar*rho*Delt*phi/sqN) + hatThPi*(thPiNext - (1 - etaLam)*thetaPi - etaLam*thetaMu - etaPi/Bbatch*Ftr*rho*Delt*Ract*psi/(sqM*sigpi2)) + hatThMu*(thMuNext - etaMu*thetaPi - (1 - etaMu)*thetaMu) + hatBpi*(bpiNext - (1 - etaLam)*bpi - etaLam*bmu) + hatBmu*(bmuNext - etaMu*bpi - (1 - etaMu)*bmu);
SkinNGQ = Fhat*(Fnext - inext - gam*rho*Ftr) + tauhat*(tau - bmu + bpi) + Dhat*(Delt - rew) + what*(wnext - w) + hatThPi*(thPiNext - (1 - etaLam)*thetaPi - etaLam*thetaMu) + hatThMu*(thMuNext - etaMu*thetaPi - (1 - etaMu)*thetaMu) + hatBpi*(bpiNext - (1 - etaLam)*bpi - etaLam*bmu) + hatBmu*(bmuNext - etaMu*bpi - (1 - etaMu)*bmu);
Jphi = Dhat*w*phi/sqN - etaW/Bbatch*fstar*rho*Delt*what*phi/sqN;
Jphip = -gam*Dhat*w*phip/sqN;
Jpsi = -tauhat*(thetaMu - thetaPi)*psi/sqM - etaPi/Bbatch*Ftr*rho*Delt*Ract*hatThPi*psi/(sqM*sigpi2);
SfeatNGQ = Jphi + Jphip + Jpsi;
AssertZero["ngq_step03_fourier_trace_split", Simplify[StotLHS - (SkinNGQ + SfeatNGQ)]];
