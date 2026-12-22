DeclarePositive["Bbatch", "Ndim", "Mdim", "sigpi", "etaw", "etapi"];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
SfourierLHS = S0 + what*(wnext - wn - cw*rho*Deltab*phis) + thpihat*(thpinext - thpi - cpi*kzero*rho*Deltab*(Ract/sigpi^2)*psis) + thmuhat*(thmunext - thmu) + Delthat*(Deltab - rrew - gammac*wn*phip/Sqrt[Ndim] + wn*phis/Sqrt[Ndim]) + tauhat*(tauval - bmu - thmu*psis/Sqrt[Mdim] + thpi*psis/Sqrt[Mdim]);
Skin = S0 + what*(wnext - wn) + thpihat*(thpinext - thpi) + thmuhat*(thmunext - thmu) + Delthat*(Deltab - rrew) + tauhat*(tauval - bmu);
Jphi = -cw*rho*Deltab*what + Delthat*wn/Sqrt[Ndim];
Jphip = -gammac*Delthat*wn/Sqrt[Ndim];
Jpsi = -cpi*kzero*rho*Deltab*Ract*thpihat/sigpi^2 + tauhat*(thpi - thmu)/Sqrt[Mdim];
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phip + Jpsi*psis)]];
