DeclarePositive["Bbatch", "Ndim", "Mdim", "etaw", "etapi", "etamu", "lamD", "sigpi", "gammaD"];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
SfourierLHS = wh*(wNext - wN - cw*kc*rho*DeltaB*phis) + pihat*(thetaPiNext - (1 - etapi*lamD)*thetaPiN - etapi*lamD*thetaMuN - cpi*fstar*rho*DeltaB*Ract*psis/(sigpi^2)) + muhat*(thetaMuNext - etamu*thetaPiN - (1 - etamu)*thetaMuN) + Dhat*(DeltaB - rB - gammaD*wN*phisp/Sqrt[Ndim] + wN*phis/Sqrt[Ndim]) + That*(tauB - (bMu - bPi) - (thetaMuN - thetaPiN)*psis/Sqrt[Mdim]);
Jphi = Dhat*wN/Sqrt[Ndim] - cw*kc*rho*DeltaB*wh;
Jphip = -gammaD*Dhat*wN/Sqrt[Ndim];
Jpsi = -cpi*fstar*rho*DeltaB*Ract*pihat/(sigpi^2) - That*(thetaMuN - thetaPiN)/Sqrt[Mdim];
Skin = wh*(wNext - wN) + pihat*(thetaPiNext - (1 - etapi*lamD)*thetaPiN - etapi*lamD*thetaMuN) + muhat*(thetaMuNext - etamu*thetaPiN - (1 - etamu)*thetaMuN) + Dhat*(DeltaB - rB) + That*(tauB - bMu + bPi);
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
