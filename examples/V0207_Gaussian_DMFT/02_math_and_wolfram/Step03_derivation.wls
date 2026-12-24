cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etap/(Bbatch*Sqrt[Mdim]);
SfourierLHS = I*(wHat*(wNext - wNow - cw*fstar*rho*Delta*phis) + thPiHat*(thPiNext - thPiNow - etap*lam*(thMuNow - thPiNow) - cpi*rho*Delta*R*psis/sigpi^2) + thMuHat*(thMuNext - thMuNow - etamu*(thPiNow - thMuNow)) + bHatPi*(bPiNext - bPiNow - etap*lam*(bMuNow - bPiNow)) + bHatMu*(bMuNext - bMuNow - etamu*(bPiNow - bMuNow)) + dHat*(Delta - sampleReward - (gamma*wNow*phisp - wNow*phis)/Sqrt[Ndim]) + tHat*(tauNow - (bMuNow - bPiNow) - (thMuNow - thPiNow)*psis/Sqrt[Mdim]));
Jphi = I*((dHat/Sqrt[Ndim])*wNow - cw*fstar*rho*Delta*wHat);
Jphip = -I*gamma*(dHat/Sqrt[Ndim])*wNow;
Jpsi = -I*(cpi*rho*Delta*R*thPiHat/sigpi^2 + tHat*(thMuNow - thPiNow)/Sqrt[Mdim]);
Skin = I*(wHat*(wNext - wNow) + thPiHat*(thPiNext - thPiNow - etap*lam*(thMuNow - thPiNow)) + thMuHat*(thMuNext - thMuNow - etamu*(thPiNow - thMuNow)) + bHatPi*(bPiNext - bPiNow - etap*lam*(bMuNow - bPiNow)) + bHatMu*(bMuNext - bMuNow - etamu*(bPiNow - bMuNow)) + dHat*(Delta - sampleReward) + tHat*(tauNow - bMuNow + bPiNow));
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
