cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
SfourierLHS = what*(wnext - wn - cw*kc*rho*Delta*phis) + hthetapi*(thetapinext - thetapi - etapi*lam*(thetamu - thetapi) - cpi*ka*rho*Delta*R*psis/sigpi^2) + hthetamu*(thetamunext - thetamu - etamu*(thetapi - thetamu)) + Deltahat*(Delta - reward - gamma*wn*phisp/Sqrt[Ndim] + wn*phis/Sqrt[Ndim]) + tauhat*(tau - bmun + bpin - (thetamu - thetapi)*psis/Sqrt[Mdim]);
Skin = what*(wnext - wn) + hthetapi*(thetapinext - thetapi - etapi*lam*(thetamu - thetapi)) + hthetamu*(thetamunext - thetamu - etamu*(thetapi - thetamu)) + Deltahat*(Delta - reward) + tauhat*(tau - bmun + bpin);
Jphi = -cw*kc*rho*Delta*what + Deltahat*wn/Sqrt[Ndim];
Jphip = -gamma*Deltahat*wn/Sqrt[Ndim];
Jpsi = -cpi*ka*rho*Delta*R*hthetapi/sigpi^2 + tauhat*(thetapi - thetamu)/Sqrt[Mdim];
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
