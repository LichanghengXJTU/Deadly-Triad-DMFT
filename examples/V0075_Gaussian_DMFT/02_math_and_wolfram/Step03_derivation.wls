DeclarePositive["Bbatch","Ndim","Mdim","sigpi"];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
SfourierLHS = I*(Xhatw*(wNext - wPar - cw*fstar*rhoVal*DeltaVal*phis) + Xhatpi*(piNext - piPar - cpi*rhoVal*DeltaVal*(aVal - piPar*psis/Sqrt[Mdim])*psis/(sigpi^2)) + Xhatmu*(muNext - muPar) + hatDelta*(DeltaVal - rVal - gam*wPar*phisp/Sqrt[Ndim] + wPar*phis/Sqrt[Ndim]) + hatTau*(tauVal - bMuVal - (muPar - piPar)*psis/Sqrt[Mdim]));
Skin = I*(Xhatw*(wNext - wPar) + Xhatpi*(piNext - piPar) + Xhatmu*(muNext - muPar) + hatDelta*(DeltaVal - rVal) + hatTau*(tauVal - bMuVal));
Jphi = I*(hatDelta*wPar/Sqrt[Ndim] - cw*Xhatw*fstar*rhoVal*DeltaVal);
Jphip = -I*gam*hatDelta*wPar/Sqrt[Ndim];
Jpsi = -I*cpi*rhoVal*DeltaVal*(aVal - piPar*psis/Sqrt[Mdim])*Xhatpi/(sigpi^2) - I*hatTau*(muPar - piPar)/Sqrt[Mdim];
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
