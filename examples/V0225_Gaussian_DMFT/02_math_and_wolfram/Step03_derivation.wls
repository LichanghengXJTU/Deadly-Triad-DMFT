fstar = dstar/qmu;
Skin = Ii*whatn*(wnext - wn) + Ii*thpihatn*(thpinext - (1 - etapi*lam)*thpin - etapi*lam*thmun) + Ii*thmuhatn*(thmunext - etamu*thpin - (1 - etamu)*thmun) + Ii*bpihatn*(bpinext - (1 - etapi*lam)*bpin - etapi*lam*bmun) + Ii*bmuhatn*(bmunext - etamu*bpin - (1 - etamu)*bmun) + Ii*tauhat*(tau - bmun + bpin) + Ii*Delhat*(Delv - rn) + Jsrc*wn;
Jphi = Ii*(Delhat*wn/Sqrt[Ndim] - cw*fstar*rho*Delv*whatn);
Jphip = -Ii*Delhat*gamma*wn/Sqrt[Ndim];
Jpsi = -Ii*(cpi*rho*Delv*Ract*thpihatn/sigpi^2 + tauhat*(thmun - thpin)/Sqrt[Mdim]);
SfourierLHS = Ii*whatn*(wnext - wn - cw*fstar*rho*Delv*phis) + Ii*thpihatn*(thpinext - (1 - etapi*lam)*thpin - etapi*lam*thmun - cpi*rho*Delv*Ract*psis/sigpi^2) + Ii*thmuhatn*(thmunext - etamu*thpin - (1 - etamu)*thmun) + Ii*bpihatn*(bpinext - (1 - etapi*lam)*bpin - etapi*lam*bmun) + Ii*bmuhatn*(bmunext - etamu*bpin - (1 - etamu)*bmun) + Ii*tauhat*(tau - bmun + bpin - (thmun - thpin)*psis/Sqrt[Mdim]) + Ii*Delhat*(Delv - rn - gamma*wn*phisp/Sqrt[Ndim] + wn*phis/Sqrt[Ndim]) + Jsrc*wn;
RHSsplit = Skin + Jphi*phis + Jphip*phisp + Jpsi*psis;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - RHSsplit]];
