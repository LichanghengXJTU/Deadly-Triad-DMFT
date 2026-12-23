SfourierLHS = ii*hatW*(wNext - wN - cw*k0nb*rhoNb*Deltanb*phiS) + ii*hatThPi*(thPiNext - (1 - etaPi*lam)*thPiN - etaPi*lam*thMuN - cpi*k0nb*rhoNb*Deltanb*Rnb*psiS/sigPi^2) + ii*hatThMu*(thMuNext - etaMu*thPiN - (1 - etaMu)*thMuN) + ii*hatBPi*(bPiNext - (1 - etaPi*lam)*bPiN - etaPi*lam*bMuN) + ii*hatBMu*(bMuNext - etaMu*bPiN - (1 - etaMu)*bMuN) + ii*hatDelta*(Deltanb - rReward - gamma*wN*phiP/Sqrt[Ndim] + wN*phiS/Sqrt[Ndim]) + ii*hatTau*(tauNb - bMuN + bPiN - (thMuN - thPiN)*psiS/Sqrt[Mdim]);
Skin = ii*hatW*(wNext - wN) + ii*hatThPi*(thPiNext - (1 - etaPi*lam)*thPiN - etaPi*lam*thMuN) + ii*hatThMu*(thMuNext - etaMu*thPiN - (1 - etaMu)*thMuN) + ii*hatBPi*(bPiNext - (1 - etaPi*lam)*bPiN - etaPi*lam*bMuN) + ii*hatBMu*(bMuNext - etaMu*bPiN - (1 - etaMu)*bMuN) + ii*hatDelta*(Deltanb - rReward) + ii*hatTau*(tauNb - bMuN + bPiN);
Jphi = -ii*cw*k0nb*rhoNb*Deltanb*hatW + ii*hatDelta*wN/Sqrt[Ndim];
Jphip = -ii*gamma*hatDelta*wN/Sqrt[Ndim];
Jpsi = -ii*cpi*k0nb*rhoNb*Deltanb*Rnb*hatThPi/sigPi^2 + ii*hatTau*(thPiN - thMuN)/Sqrt[Mdim];
SfactorRHS = Skin + Jphi*phiS + Jphip*phiP + Jpsi*psiS;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - SfactorRHS]];
