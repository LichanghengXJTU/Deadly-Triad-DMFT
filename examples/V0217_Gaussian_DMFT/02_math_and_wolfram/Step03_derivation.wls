DeclarePositive["sigpi", "sigmu", "etaw", "etapi", "etamu", "lam", "gam", "Bbatch", "Ndim", "Mdim"];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
SfourierLHS = What*(wn1 - wn) + ThetaHatPi*(thetaPi1 - thetaPi - etapi*lam*(thetaMu - thetaPi)) + ThetaHatMu*(thetaMu1 - thetaMu - etamu*(thetaPi - thetaMu)) + DeltaHat*(DelVal - rval - gam*wn*phisp/Sqrt[Ndim] + wn*phis/Sqrt[Ndim]) + TauHat*(tauVal + bpi - bmu + (thetaPi - thetaMu)*psis/Sqrt[Mdim]) - cw*rho*DelVal*What*phis - cpi*fstar*rho*DelVal*(Rval/sigpi^2)*ThetaHatPi*psis;
Jphi = DeltaHat*wn/Sqrt[Ndim] - cw*rho*DelVal*What;
Jphip = -gam*DeltaHat*wn/Sqrt[Ndim];
Jpsi = TauHat*(thetaPi - thetaMu)/Sqrt[Mdim] - cpi*fstar*rho*DelVal*(Rval/sigpi^2)*ThetaHatPi;
Skin = What*(wn1 - wn) + ThetaHatPi*(thetaPi1 - thetaPi - etapi*lam*(thetaMu - thetaPi)) + ThetaHatMu*(thetaMu1 - thetaMu - etamu*(thetaPi - thetaMu)) + DeltaHat*(DelVal - rval) + TauHat*(tauVal + bpi - bmu);
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
