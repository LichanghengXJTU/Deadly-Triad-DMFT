DeclarePositive["Ndim", "Mdim", "sigpi", "gamma"];
SfourierLHS = Xhatw*(wNext - wNow - cw*kzero*rho*DeltaLoc*phis) + Xhatpi*(tpNext - tpNow - cpi*rho*DeltaLoc*RLoc*psis/sigpi^2) + Xhatmu*(tmNext - tmNow) + XhatDelta*(DeltaLoc - rNow - gamma*wNow*phisp/Sqrt[Ndim] + wNow*phis/Sqrt[Ndim]) + XhatTau*(tauLoc - bmu - tmNow*psis/Sqrt[Mdim] + tpNow*psis/Sqrt[Mdim]) + XhatR*(RLoc - aNow + tpNow*psis/Sqrt[Mdim]);
Skin = Xhatw*(wNext - wNow) + Xhatpi*(tpNext - tpNow) + Xhatmu*(tmNext - tmNow) + XhatDelta*DeltaLoc - XhatDelta*rNow + XhatTau*tauLoc - XhatTau*bmu + XhatR*RLoc - XhatR*aNow;
Jphi = XhatDelta*wNow/Sqrt[Ndim] - cw*Xhatw*kzero*rho*DeltaLoc;
Jphip = -gamma*XhatDelta*wNow/Sqrt[Ndim];
Jpsi = ((XhatTau + XhatR)*tpNow - XhatTau*tmNow)/Sqrt[Mdim] - cpi*Xhatpi*rho*DeltaLoc*RLoc/sigpi^2;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
