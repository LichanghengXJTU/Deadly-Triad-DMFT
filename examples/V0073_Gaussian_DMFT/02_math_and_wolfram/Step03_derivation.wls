DeclarePositive["Ndim", "Mdim", "Bbatch", "sigpi"];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
SfourierLHS = ii*whatn*(wnp - wn - cw*kc*rhoB*Deltatd*phis) + ii*thpinhat*(thpip - thpin - cpi*fstar*rhoB*Deltatd*Ract*psis/sigpi^2) + ii*thmunhat*(thmup - thmun) + ii*deltahat*(Deltatd - rB - gam*wn*phisp/Sqrt[Ndim] + wn*phis/Sqrt[Ndim]) + ii*tauhat*(taun - bmu - thmun*psis/Sqrt[Mdim] + thpin*psis/Sqrt[Mdim]);
Skin = ii*whatn*(wnp - wn) + ii*thpinhat*(thpip - thpin) + ii*thmunhat*(thmup - thmun) + ii*deltahat*(Deltatd - rB) + ii*tauhat*(taun - bmu);
Jphi = ii*(deltahat*wn/Sqrt[Ndim] - cw*kc*rhoB*Deltatd*whatn);
Jphip = -ii*gam*deltahat*wn/Sqrt[Ndim];
Jpsi = ii*(tauhat*(thpin - thmun)/Sqrt[Mdim] - cpi*fstar*rhoB*Deltatd*Ract*thpinhat/sigpi^2);
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
