DeclarePositive["Ndim", "Mdim", "Bbatch", "etaw", "etapi", "sigpi", "gam"];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
SfourierLHS = Xhatw*(Xnextw - Xw) + Xhatpi*(Xnextpi - Xpi) + Xhatmu*(Xnextmu - Xmu) + Dh*(Delta - rr - gam*Xw*phisp/Sqrt[Ndim] + Xw*phis/Sqrt[Ndim]) + Th*(tau - bmu - Xmu*psis/Sqrt[Mdim] + Xpi*psis/Sqrt[Mdim]) - cw*fstar*rho*Delta*Xhatw*phis - cpi*kzero*rho*Delta*Ract*Xhatpi*psis/sigpi^2;
Skin = Xhatw*(Xnextw - Xw) + Xhatpi*(Xnextpi - Xpi) + Xhatmu*(Xnextmu - Xmu) + Dh*(Delta - rr) + Th*(tau - bmu);
Jphi = Dh*Xw/Sqrt[Ndim] - cw*fstar*rho*Delta*Xhatw;
Jphip = -gam*Dh*Xw/Sqrt[Ndim];
Jpsi = Th*(Xpi - Xmu)/Sqrt[Mdim] - cpi*kzero*rho*Delta*Ract*Xhatpi/sigpi^2;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
