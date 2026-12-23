SfourierLHS = Xhatw*(wNext - wN - cw*k0v*rhoN*DeltaN*phis) + Xhatpi*(thetaPiNext - thetaPiN - cpi*fcur*rhoN*DeltaN*Ract*psis/sigpi^2) + Xhatmu*(thetaMuNext - thetaMuN - cmu*(thetaPiN - thetaMuN)) + Xhateta*(etaNext - etaN - ceta*(isrc + gamma*rhoN*fcur - fpcur)*psisp) + Delthat*(DeltaN - rN - gamma*wN*phisp*invSN + wN*phis*invSN) + tauhat*(tauN - bmuN + (thetaPiN - thetaMuN)*psis*invSM) + fhat*(fcur - 1 - etaN*psis*invSM) + fpConj*(fpcur - 1 - etaN*psisp*invSM);
Skin = Xhatw*(wNext - wN) + Xhatpi*(thetaPiNext - thetaPiN) + Xhatmu*(thetaMuNext - thetaMuN - cmu*(thetaPiN - thetaMuN)) + Xhateta*(etaNext - etaN) + Delthat*(DeltaN - rN) + tauhat*(tauN - bmuN) + fhat*(fcur - 1) + fpConj*(fpcur - 1);
Jphi = Delthat*wN*invSN - cw*k0v*rhoN*DeltaN*Xhatw;
Jphip = -gamma*Delthat*wN*invSN;
Jpsi = -cpi*fcur*rhoN*DeltaN*Ract*Xhatpi/sigpi^2 + tauhat*(thetaPiN - thetaMuN)*invSM - fhat*etaN*invSM;
Jpsip = -ceta*(isrc + gamma*rhoN*fcur - fpcur)*Xhateta - fpConj*etaN*invSM;
SfourierRHS = Skin + Jphi*phis + Jphip*phisp + Jpsi*psis + Jpsip*psisp;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - SfourierRHS]];
