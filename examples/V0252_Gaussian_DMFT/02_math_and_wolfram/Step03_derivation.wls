DeclarePositive["gamma", "Ndim", "Mdim", "Bbatch", "sigpi", "sigmamu"];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
SfourierLHS = Xhatw*(wNext - wn - cw*fstar*rho*Delta*phis) + Xhatpi*(thpiNext - (1 - etapi*lam)*thpin - etapi*lam*thmun - cpi*fstar*rho*Delta*Ract*psis/sigpi^2) + Xhatmu*(thmuNext - (1 - etamu)*thmun - etamu*thpin) + Dhat*(Delta - rnb - wn*(gamma*phisp - phis)/Sqrt[Ndim]) + That*(tau - bmun + bpin + (thpin - thmun)*psis/Sqrt[Mdim]);
Skin = Xhatw*(wNext - wn) + Xhatpi*(thpiNext - (1 - etapi*lam)*thpin - etapi*lam*thmun) + Xhatmu*(thmuNext - (1 - etamu)*thmun - etamu*thpin) + Dhat*(Delta - rnb) + That*(tau - bmun + bpin);
Jphi = Dhat*wn/Sqrt[Ndim] - cw*fstar*rho*Delta*Xhatw;
Jphip = -gamma*Dhat*wn/Sqrt[Ndim];
Jpsi = That*(thpin - thmun)/Sqrt[Mdim] - cpi*fstar*rho*Delta*Ract*Xhatpi/sigpi^2;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
