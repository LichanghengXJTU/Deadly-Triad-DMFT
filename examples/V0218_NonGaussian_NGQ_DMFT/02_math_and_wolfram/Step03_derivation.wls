DeclarePositive["gamma", "rho", "sigpi", "Ftr", "etaW", "etaPi", "etaMu", "Bbatch", "Ndim", "Mdim"];
sN = 1/Sqrt[Ndim];
sM = 1/Sqrt[Mdim];
Fw = rho*Delta;
Fpi = Ftr*rho*Delta*Ract/sigpi^2;
StotLHS = DeltaHat*(Delta - r - gamma*sN*w*phip + sN*w*phi) + TauHat*(tau - bmu + bpi + sM*(thetaPi - thetaMu)*psi) + Fhat*(Fnext - inext - gamma*rho*Ftr) + wHat*(wnext - w - etaW*Fw*sN*phi/Bbatch) + piHat*(thetaPiNext - (1 - etaPi*lambda)*thetaPi - etaPi*lambda*thetaMu - (etaPi/Bbatch)*Fpi*sM*psi) + muHat*(thetaMuNext - (1 - etaMu)*thetaMu - etaMu*thetaPi);
SkinNGQ = DeltaHat*(Delta - r) + TauHat*(tau - bmu + bpi) + Fhat*(Fnext - inext - gamma*rho*Ftr) + wHat*(wnext - w) + piHat*(thetaPiNext - (1 - etaPi*lambda)*thetaPi - etaPi*lambda*thetaMu) + muHat*(thetaMuNext - (1 - etaMu)*thetaMu - etaMu*thetaPi);
SfeatNGQ = sN*(DeltaHat*w - wHat*etaW*Fw/Bbatch)*phi - gamma*sN*DeltaHat*w*phip + sM*(TauHat*(thetaPi - thetaMu) - piHat*(etaPi/Bbatch)*Fpi)*psi;
AssertZero["ngq_step03_fourier_trace_split", Expand[StotLHS - (SkinNGQ + SfeatNGQ)]];
