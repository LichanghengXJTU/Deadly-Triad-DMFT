SfourierLHS = What*(wNext - wN - cw*rhoVal*DeltaVal*kzero*phiS) + ThetaPiHat*(thetaPiNext - thetaPiN - etapi*lam*(thetaMuN - thetaPiN) - cpi*fstar*rhoVal*DeltaVal*Ract*psiS/(sigpi^2)) + ThetaMuHat*(thetaMuNext - thetaMuN - etamu*(thetaPiN - thetaMuN)) + bPiHat*(bPiNext - bPiN - etapi*lam*(bMuN - bPiN)) + bMuHat*(bMuNext - bMuN - etamu*(bPiN - bMuN)) + DeltaHat*(DeltaVal - rVal - gammaVal*wN*phiSp/Sqrt[Ndim] + wN*phiS/Sqrt[Ndim]) + tauHat*(tauVal - (bMuN - bPiN) - (thetaMuN - thetaPiN)*psiS/Sqrt[Mdim]);
Skin = What*(wNext - wN) + ThetaPiHat*(thetaPiNext - thetaPiN - etapi*lam*(thetaMuN - thetaPiN)) + ThetaMuHat*(thetaMuNext - thetaMuN - etamu*(thetaPiN - thetaMuN)) + bPiHat*(bPiNext - bPiN - etapi*lam*(bMuN - bPiN)) + bMuHat*(bMuNext - bMuN - etamu*(bPiN - bMuN)) + DeltaHat*(DeltaVal - rVal) + tauHat*(tauVal - (bMuN - bPiN));
Jphi = -cw*rhoVal*DeltaVal*kzero*What + DeltaHat*wN/Sqrt[Ndim];
Jphip = -gammaVal*DeltaHat*wN/Sqrt[Ndim];
Jpsi = -cpi*fstar*rhoVal*DeltaVal*Ract*ThetaPiHat/(sigpi^2) - tauHat*(thetaMuN - thetaPiN)/Sqrt[Mdim];
SfourierRHS = Skin + Jphi*phiS + Jphip*phiSp + Jpsi*psiS;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - SfourierRHS]];
