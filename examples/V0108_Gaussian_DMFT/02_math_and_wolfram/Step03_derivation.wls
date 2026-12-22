DeclarePositive["Ndim", "Mdim", "sigpi", "cw", "cpi"];
SfullLHS = ii*what*(wnext - wn - cw*rhoval*Deltaval*phis) + ii*thpihat*(thpinext - thpin - cpi*rhoval*Deltaval*Rval*psis/sigpi^2) + ii*thmuhat*(thmunext - thmun) + ii*Deltahat*(Deltaval - rval - gamma*wn*phisp/Sqrt[Ndim] + wn*phis/Sqrt[Ndim]) + ii*tauhat*(tauval - bmu + (thpin - thmun)*psis/Sqrt[Mdim]);
Skin = ii*what*(wnext - wn) + ii*thpihat*(thpinext - thpin) + ii*thmuhat*(thmunext - thmun) + ii*Deltahat*(Deltaval - rval) + ii*tauhat*(tauval - bmu);
Jphi = -ii*cw*rhoval*Deltaval*what + ii*Deltahat*wn/Sqrt[Ndim];
Jphip = -ii*gamma*Deltahat*wn/Sqrt[Ndim];
Jpsi = -ii*cpi*rhoval*Deltaval*Rval*thpihat/sigpi^2 + ii*tauhat*(thpin - thmun)/Sqrt[Mdim];
SfullRHS = Skin + Jphi*phis + Jphip*phisp + Jpsi*psis;
AssertZero["step03_fourier_current_split", Expand[SfullLHS - SfullRHS]];
