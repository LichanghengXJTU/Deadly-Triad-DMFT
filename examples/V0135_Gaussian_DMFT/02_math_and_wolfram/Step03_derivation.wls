DeclarePositive["Ndim", "Mdim", "Bbatch", "sigpi"];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
SfourierLHS = hw*(wnp - wn) + htpi*(tpip - tpi) + htmu*(tmup - tmu - etamu*(tpi - tmu)) + hD*(Delta - r - gamma*wn*phisp/Sqrt[Ndim] + wn*phis/Sqrt[Ndim]) + htau*(tau - detmu - tmu*psis/Sqrt[Mdim] + tpi*psis/Sqrt[Mdim]) - cw*hw*rho*Delta*phis - cpi*htpi*fstar*rho*Delta*R*psis/sigpi^2;
Skin = hw*(wnp - wn) + htpi*(tpip - tpi) + htmu*(tmup - tmu - etamu*(tpi - tmu)) + hD*(Delta - r) + htau*(tau - detmu);
Jphi = hD*wn/Sqrt[Ndim] - cw*rho*Delta*hw;
Jphip = -gamma*hD*wn/Sqrt[Ndim];
Jpsi = htau*(tpi - tmu)/Sqrt[Mdim] - cpi*fstar*rho*Delta*R*htpi/sigpi^2;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
