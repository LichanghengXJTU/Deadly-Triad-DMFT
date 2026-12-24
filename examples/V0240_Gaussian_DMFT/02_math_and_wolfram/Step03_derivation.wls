DeclarePositive["Bbatch", "Ndim", "Mdim", "sigpi"];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
SfourierLHS = imag*hatw*(wnext - w) + imag*hatpi*(thpinext - (1 - etapi*lam)*thpi - etapi*lam*thmu) + imag*hatmu*(thmunext - etamu*thpi - (1 - etamu)*thmu) + imag*hatD*(Delv - rval - gam*w*phisp/Sqrt[Ndim] + w*phis/Sqrt[Ndim]) + imag*hatTau*(Tauv - (bmu - bpi) - (thmu - thpi)*psis/Sqrt[Mdim]) - imag*cw*hatw*rho*Delv*phis - imag*cpi*hatpi*rho*Delv*Ract*psis/sigpi^2;
Skin = imag*hatw*(wnext - w) + imag*hatpi*(thpinext - (1 - etapi*lam)*thpi - etapi*lam*thmu) + imag*hatmu*(thmunext - etamu*thpi - (1 - etamu)*thmu) + imag*hatD*(Delv - rval) + imag*hatTau*(Tauv - (bmu - bpi));
Jphi = imag*hatD*w/Sqrt[Ndim] - imag*cw*rho*Delv*hatw;
Jphip = -imag*gam*hatD*w/Sqrt[Ndim];
Jpsi = -imag*hatTau*(thmu - thpi)/Sqrt[Mdim] - imag*cpi*rho*Delv*Ract*hatpi/sigpi^2;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
