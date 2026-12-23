DeclarePositive["Bbatch", "Ndim", "Mdim", "sigpi"];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
SfourierLHS = wHat*(wNext - wNow - cw*kzero*rhoL*Deltal*phis) + thPiHat*(thPiNext - thPiNow - cpi*rhoL*Deltal*Ract*psis/sigpi^2) + thMuHat*(thMuNext - thMuNow - etamu*(thPiNow - thMuNow)) + DeltaHat*(Deltal - rstep - gamman*wNow*phisp/Sqrt[Ndim] + wNow*phis/Sqrt[Ndim]) + tauHat*(taul - bmuN + (thPiNow - thMuNow)*psis/Sqrt[Mdim]);
Skin = wHat*(wNext - wNow) + thPiHat*(thPiNext - thPiNow) + thMuHat*(thMuNext - thMuNow - etamu*(thPiNow - thMuNow)) + DeltaHat*(Deltal - rstep) + tauHat*(taul - bmuN);
Jphi = -cw*kzero*rhoL*Deltal*wHat + DeltaHat*wNow/Sqrt[Ndim];
Jphip = -DeltaHat*gamman*wNow/Sqrt[Ndim];
Jpsi = -cpi*thPiHat*rhoL*Deltal*Ract/sigpi^2 + tauHat*(thPiNow - thMuNow)/Sqrt[Mdim];
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
