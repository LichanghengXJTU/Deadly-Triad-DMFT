StotLHS = wHat*(wnext-wcur) + thetaPiHat*(thetaPiNext-thetaPiCur) + thetaMuHat*(thetaMuNext-thetaMuCur) + Fhat*(Fnext-inext-gamma*rho*Ftr) + DeltaHat*(Delta-r-gamma*wcur*phiPrime/Sqrt[Ndim]+wcur*phi/Sqrt[Ndim]) + tauHat*(tau-bmu-thetaMuCur*psi/Sqrt[Mdim]+thetaPiCur*psi/Sqrt[Mdim]) - wHat*etaW*Ftr*rho*Delta*phi/(Bbatch*Sqrt[Ndim]) - thetaPiHat*etaPi*rho*Delta*Ract*psi/(Bbatch*Sqrt[Mdim]*sigpi^2);
SkinNGQ = wHat*(wnext-wcur) + thetaPiHat*(thetaPiNext-thetaPiCur) + thetaMuHat*(thetaMuNext-thetaMuCur) + Fhat*(Fnext-inext-gamma*rho*Ftr) + DeltaHat*(Delta-r) + tauHat*(tau-bmu);
Jphi = DeltaHat*wcur/Sqrt[Ndim] - etaW*wHat*Ftr*rho*Delta/(Bbatch*Sqrt[Ndim]);
JphiPrime = -gamma*DeltaHat*wcur/Sqrt[Ndim];
Jpsi = -etaPi*thetaPiHat*rho*Delta*Ract/(Bbatch*Sqrt[Mdim]*sigpi^2) + tauHat*(thetaPiCur-thetaMuCur)/Sqrt[Mdim];
SfeatNGQ = Jphi*phi + JphiPrime*phiPrime + Jpsi*psi;
AssertZero["ngq_step03_fourier_trace_split", Expand[StotLHS - (SkinNGQ + SfeatNGQ)]];
