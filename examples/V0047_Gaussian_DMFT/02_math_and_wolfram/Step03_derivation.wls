SfourierLHS = wHat*(wNext - wn - cw*kc*rho*Delta*phis) + thpiHat*(thpiNext - thpi - cpi*rho*Delta*R*psis/sigpi^2) + thmuHat*(thmuNext - thmu) + DeltaHat*(Delta - r - gamma*wn*phisp/Sqrt[Ndim] + wn*phis/Sqrt[Ndim]) + tauHat*(tau - bmu + (thpi - thmu)*psis/Sqrt[Mdim]);
Skin = wHat*(wNext - wn) + thpiHat*(thpiNext - thpi) + thmuHat*(thmuNext - thmu) + DeltaHat*(Delta - r) + tauHat*(tau - bmu);
Jphi = DeltaHat*wn/Sqrt[Ndim] - cw*kc*rho*Delta*wHat;
Jphip = -gamma*DeltaHat*wn/Sqrt[Ndim];
Jpsi = -cpi*rho*Delta*R*thpiHat/sigpi^2 + tauHat*(thpi - thmu)/Sqrt[Mdim];
SsplitRHS = Skin + Jphi*phis + Jphip*phisp + Jpsi*psis;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - SsplitRHS]];
