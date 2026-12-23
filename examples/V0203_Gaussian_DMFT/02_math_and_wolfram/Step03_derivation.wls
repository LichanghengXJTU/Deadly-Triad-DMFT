DeclarePositive["Bbatch", "Ndim", "Mdim", "etaw", "etap", "etamu", "lam", "sigpi", "sigmu", "ka", "kc", "rho", "gamma"];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etap/(Bbatch*Sqrt[Mdim]);
SfourierLHS = hatw*(wnp - wn - cw*kc*rho*Delta*phis) + hatpi*(thetapinp - (1 - etap*lam)*thetapin - etap*lam*thetamun - cpi*ka*rho*Delta*(tau + sigmu*xi)*psis/sigpi^2) + hatmu*(thetamunp - etamu*thetapin - (1 - etamu)*thetamun) + hatbpi*(bpinp - (1 - etap*lam)*bpin - etap*lam*bmun) + hatbmu*(bmunp - etamu*bpin - (1 - etamu)*bmun) + hattau*(tau - bmun + bpin + (thetapin - thetamun)*psis/Sqrt[Mdim]) + hatDelta*(Delta - rr - gamma*wn*phisp/Sqrt[Ndim] + wn*phis/Sqrt[Ndim]);
Skin = hatw*(wnp - wn) + hatpi*(thetapinp - (1 - etap*lam)*thetapin - etap*lam*thetamun) + hatmu*(thetamunp - etamu*thetapin - (1 - etamu)*thetamun) + hatbpi*(bpinp - (1 - etap*lam)*bpin - etap*lam*bmun) + hatbmu*(bmunp - etamu*bpin - (1 - etamu)*bmun) + hattau*(tau - bmun + bpin) + hatDelta*(Delta - rr);
Jphi = hatDelta*wn/Sqrt[Ndim] - cw*kc*rho*Delta*hatw;
Jphip = -gamma*hatDelta*wn/Sqrt[Ndim];
Jpsi = hattau*(thetapin - thetamun)/Sqrt[Mdim] - cpi*ka*rho*Delta*(tau + sigmu*xi)*hatpi/sigpi^2;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
