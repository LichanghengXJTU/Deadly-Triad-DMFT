DeclarePositive["Ndim", "Mdim", "sigpi"];
SfourierLHS = hatw*(wNext - wN - cw*kc*rho*Deltav*phis) + hatpi*(thetaPiNext - thetaPiN - cpi*rho*Deltav*Rval*psis/sigpi^2) + hatmu*(thetaMuNext - thetaMuN) + hattau*(tau - bmu - thetaMu*psis/Sqrt[Mdim] + thetaPi*psis/Sqrt[Mdim]) + hatDelta*(Deltav - rval - gamma*wN*phisp/Sqrt[Ndim] + wN*phis/Sqrt[Ndim]);
Jphi = hatDelta*wN/Sqrt[Ndim] - cw*kc*rho*Deltav*hatw;
Jphip = -gamma*hatDelta*wN/Sqrt[Ndim];
Jpsi = hattau*(thetaPi - thetaMu)/Sqrt[Mdim] - cpi*rho*Deltav*Rval*hatpi/sigpi^2;
Skin = hatw*(wNext - wN) + hatpi*(thetaPiNext - thetaPiN) + hatmu*(thetaMuNext - thetaMuN) + hattau*(tau - bmu) + hatDelta*(Deltav - rval);
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
