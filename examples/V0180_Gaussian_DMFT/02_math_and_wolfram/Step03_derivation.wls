DeclarePositive["Ndim", "Mdim", "Bbatch", "sigpi", "cw", "cpi"];
SfourierLHS = iunit*what*(wnext - wn - cw*kc*rho*Delt*phis) + iunit*thpihat*(thpinext - thpin - cpi*ka*rho*Delt*Ract*psis/(sigpi^2)) + iunit*thmuhat*(thmunext - thmun - etamu*(thpin - thmun)) + iunit*dhat*(Delt - rsrc - gamma*wn*phisp/Sqrt[Ndim] + wn*phis/Sqrt[Ndim]) + iunit*tauhat*(tauval - bmu + (thpin - thmun)*psis/Sqrt[Mdim]);
Skin = iunit*what*(wnext - wn) + iunit*thpihat*(thpinext - thpin) + iunit*thmuhat*(thmunext - thmun - etamu*(thpin - thmun)) + iunit*dhat*(Delt - rsrc) + iunit*tauhat*(tauval - bmu);
Jphi = -iunit*cw*what*kc*rho*Delt + iunit*dhat*wn/Sqrt[Ndim];
Jphip = -iunit*dhat*gamma*wn/Sqrt[Ndim];
Jpsi = -iunit*cpi*thpihat*ka*rho*Delt*Ract/(sigpi^2) + iunit*tauhat*(thpin - thmun)/Sqrt[Mdim];
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
