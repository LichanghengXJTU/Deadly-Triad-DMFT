cw = etaw/(Bbatch*Sqrt[Ndim]);
cp = etap/(Bbatch*Sqrt[Mdim]);
SfourierLHS = Xhatw*(wnext - wn - cw*fstar*rho*Del*phis) + Xhatpi*(pinext - pn - cp*fstar*rho*Del*R*psis/sigpi^2) + Xhatmu*(munext - mun) + Dhat*(Del - r - gamma*wn*phisp/Sqrt[Ndim] + wn*phis/Sqrt[Ndim]) + That*(tau - bmu - mun*psis/Sqrt[Mdim] + pn*psis/Sqrt[Mdim]);
Skin = Xhatw*(wnext - wn) + Xhatpi*(pinext - pn) + Xhatmu*(munext - mun) + Dhat*(Del - r) + That*(tau - bmu);
Jphi = -cw*fstar*rho*Del*Xhatw + Dhat*wn/Sqrt[Ndim];
Jphip = -gamma*Dhat*wn/Sqrt[Ndim];
Jpsi = -cp*fstar*rho*Del*R*Xhatpi/sigpi^2 + That*(pn - mun)/Sqrt[Mdim];
SfourierRHS = Skin + Jphi*phis + Jphip*phisp + Jpsi*psis;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - SfourierRHS]];
