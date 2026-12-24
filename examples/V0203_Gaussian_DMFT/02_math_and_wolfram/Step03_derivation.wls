DeclarePositive["Bbatch", "Ndim", "Mdim", "etaw", "etapi", "etamu", "lam", "gamma"];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
SfourierLHS = I*Xhatw*(wnp1 - wn) + I*Xhatpi*(thpinp1 - (1 - etapi*lam)*thpin - etapi*lam*thmun) + I*Xhatmu*(thmunp1 - etamu*thpin - (1 - etamu)*thmun) + I*tauhat*(tau - (bmun - bpin) - (thmun - thpin)*psis/Sqrt[Mdim]) + I*Deltahat*(Deltaval - r - wn*(gamma*phisp - phis)/Sqrt[Ndim]) - I*cw*Xhatw*kc*rho*Deltaval*phis - I*cpi*Xhatpi*rho*Deltaval*Rval*psis/sigpi^2;
Skin = I*Xhatw*(wnp1 - wn) + I*Xhatpi*(thpinp1 - (1 - etapi*lam)*thpin - etapi*lam*thmun) + I*Xhatmu*(thmunp1 - etamu*thpin - (1 - etamu)*thmun) + I*tauhat*(tau - (bmun - bpin)) + I*Deltahat*(Deltaval - r);
Jphi = I*Deltahat*wn/Sqrt[Ndim] - I*cw*kc*rho*Deltaval*Xhatw;
Jphip = -I*gamma*Deltahat*wn/Sqrt[Ndim];
Jpsi = I*tauhat*(thpin - thmun)/Sqrt[Mdim] - I*cpi*rho*Deltaval*Rval*Xhatpi/sigpi^2;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
