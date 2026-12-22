StotLHS = Fhat*(Fnext - inext - gam*rho*Ftr) + tauhat*(tau - bmu - thmu*psis/Sqrt[Mdim] + thpi*psis/Sqrt[Mdim]) + dhat*(Delta - r - gam*w*phip/Sqrt[Ndim] + w*ph/Sqrt[Ndim]) + whHat*(wnext - w) + thpiHat*(thpinext - thpi) + thmuHat*(thmunext - thmu) - etaw/(Bbatch*Sqrt[Ndim])*rho*Delta*whHat*ph - etap/(Bbatch*Sqrt[Mdim])*Ftr*rho*Delta*Ract/sigpi^2*thpiHat*psis;
SkinNGQ = Fhat*(Fnext - inext - gam*rho*Ftr) + tauhat*(tau - bmu) + dhat*(Delta - r) + whHat*(wnext - w) + thpiHat*(thpinext - thpi) + thmuHat*(thmunext - thmu);
Jphi = dhat*w/Sqrt[Ndim] - etaw/(Bbatch*Sqrt[Ndim])*rho*Delta*whHat;
Jphip = -gam*dhat*w/Sqrt[Ndim];
Jpsi = tauhat*(thpi - thmu)/Sqrt[Mdim] - etap/(Bbatch*Sqrt[Mdim])*Ftr*rho*Delta*Ract/sigpi^2*thpiHat;
SfeatNGQ = Jphi*ph + Jphip*phip + Jpsi*psis;
AssertZero["ngq_step03_fourier_trace_split", Expand[StotLHS - (SkinNGQ + SfeatNGQ)]];
