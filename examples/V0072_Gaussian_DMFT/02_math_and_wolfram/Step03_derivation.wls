DeclarePositive["Ndim", "Mdim", "sigpi", "gamma", "rho", "cw", "cpi"];
SfourierLHS = wHat*(wnext - wn - cw*k0*rho*Deltan*phis) + thPiHat*(thPinext - thPin - cpi*k0*rho*Deltan*Rn*psis/sigpi^2) + thMuHat*(thMunext - thMun) + Deltahat*(Deltan - rn + wn*phis/Sqrt[Ndim] - gamma*wn*phipsp/Sqrt[Ndim]) + tauhat*(taun - bmu + (thPin - thMun)*psis/Sqrt[Mdim]);
Skin = wHat*(wnext - wn) + thPiHat*(thPinext - thPin) + thMuHat*(thMunext - thMun) + Deltahat*(Deltan - rn) + tauhat*(taun - bmu);
Jphi = Deltahat*wn/Sqrt[Ndim] - cw*k0*rho*Deltan*wHat;
Jphip = -gamma*Deltahat*wn/Sqrt[Ndim];
Jpsi = tauhat*(thPin - thMun)/Sqrt[Mdim] - cpi*k0*rho*Deltan*Rn*thPiHat/sigpi^2;
SfourierRHS = Skin + Jphi*phis + Jphip*phipsp + Jpsi*psis;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - SfourierRHS]];
