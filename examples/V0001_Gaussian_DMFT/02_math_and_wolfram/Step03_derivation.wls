DeclarePositive["Ndim", "Mdim", "Bbatch", "sigpi"];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
SfourierLHS = what*(wnext - wn - cw*rho*dlt*phis) + thpihat*(thpinext - thpin - cpi*rho*dlt*Ract*psis/sigpi^2) + thmuhat*(thmunext - thmun) + deltahat*(dlt - rloc - gam*wn*phisp/Sqrt[Ndim] + wn*phis/Sqrt[Ndim]) + tauhat*(tauval - bmu + thpin*psis/Sqrt[Mdim] - thmun*psis/Sqrt[Mdim]);
Skin = what*(wnext - wn) + thpihat*(thpinext - thpin) + thmuhat*(thmunext - thmun) + deltahat*(dlt - rloc) + tauhat*(tauval - bmu);
Jphi = deltahat*wn/Sqrt[Ndim] - cw*rho*dlt*what;
Jphip = -gam*deltahat*wn/Sqrt[Ndim];
Jpsi = tauhat*(thpin - thmun)/Sqrt[Mdim] - cpi*rho*dlt*Ract*thpihat/sigpi^2;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
