cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
SfourierLHS = Xhatw*(wNext - wN) + Xhatpi*(thPiNext - thPi) + Xhatmu*(thMuNext - thMu - etamu*(thPi - thMu)) + XhatD*(DeltaVal - rVal - gam*wN*phisp/Sqrt[Ndim] + wN*phis/Sqrt[Ndim]) + XhatT*(tauVal - bbase - thMu*psis/Sqrt[Mdim] + thPi*psis/Sqrt[Mdim]) - cw*fstar*rhoVal*DeltaVal*Xhatw*phis - cpi*k0Val*rhoVal*DeltaVal*Rval*Xhatpi*psis/sigpi^2;
Skin = Xhatw*(wNext - wN) + Xhatpi*(thPiNext - thPi) + Xhatmu*(thMuNext - thMu - etamu*(thPi - thMu)) + XhatD*(DeltaVal - rVal) + XhatT*(tauVal - bbase);
Jphi = XhatD*wN/Sqrt[Ndim] - cw*fstar*rhoVal*DeltaVal*Xhatw;
Jphip = -gam*XhatD*wN/Sqrt[Ndim];
Jpsi = XhatT*(thPi - thMu)/Sqrt[Mdim] - cpi*k0Val*rhoVal*DeltaVal*Rval*Xhatpi/sigpi^2;
RHS = Skin + Jphi*phis + Jphip*phisp + Jpsi*psis;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - RHS]];
