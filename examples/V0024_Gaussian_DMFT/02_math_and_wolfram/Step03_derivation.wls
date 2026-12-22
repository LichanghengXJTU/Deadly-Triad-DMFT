DeclarePositive["Ndim", "Mdim", "Bbatch", "sigpi", "gamma"];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
SfourierLHS = hatw*(wNext - wn - cw*kc*rho*Deltab*phis) + hatpi*(piNext - pin - cpi*ka*rho*Deltab*Ract/sigpi^2*psis) + hatmu*(muNext - mun) + hatDelta*(Deltab - rfield - gamma*wn*phisp/Sqrt[Ndim] + wn*phis/Sqrt[Ndim]) + hatTau*(tauB - bmu - mun*psis/Sqrt[Mdim] + pin*psis/Sqrt[Mdim]);
Skin = hatw*(wNext - wn) + hatpi*(piNext - pin) + hatmu*(muNext - mun) + hatDelta*(Deltab - rfield) + hatTau*(tauB - bmu);
Jphi = hatDelta*wn/Sqrt[Ndim] - cw*kc*rho*Deltab*hatw;
Jphip = -gamma*hatDelta*wn/Sqrt[Ndim];
Jpsi = hatTau*(pin - mun)/Sqrt[Mdim] - cpi*ka*rho*Deltab*Ract/sigpi^2*hatpi;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
