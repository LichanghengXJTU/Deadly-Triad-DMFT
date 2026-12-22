DeclarePositive["Ndim", "Mdim", "Bbatch", "sigpi", "etaw", "etapi", "gamma"];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
SfourierLHS = Xhatw*(wnp1 - wn - cw*rhob*Deltab*phis) + Xhatthpi*(thpip1 - thpin - cpi*kzero*rhob*Deltab*(aact - thpin*psis/Sqrt[Mdim])*psis/sigpi^2) + Xhatthmu*(thmup1 - thmun) + XhatDelta*(Deltab - rval - gamma*wn*phisp/Sqrt[Ndim] + wn*phis/Sqrt[Ndim]) + Xhattau*(taub - bmu - thmun*psis/Sqrt[Mdim] + thpin*psis/Sqrt[Mdim]);
Skin = Xhatw*(wnp1 - wn) + Xhatthpi*(thpip1 - thpin) + Xhatthmu*(thmup1 - thmun) + XhatDelta*(Deltab - rval) + Xhattau*(taub - bmu);
Jphi = XhatDelta*wn/Sqrt[Ndim] - cw*Xhatw*rhob*Deltab;
Jphip = -gamma*XhatDelta*wn/Sqrt[Ndim];
Jpsi = Xhattau*(thpin - thmun)/Sqrt[Mdim] - Xhatthpi*cpi*kzero*rhob*Deltab*(aact - thpin*psis/Sqrt[Mdim])/sigpi^2;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
