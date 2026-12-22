DeclarePositive["Ndim", "Mdim", "sigpi", "cw", "cpi", "gamma"];
SfourierLHS = ii*(What*(wnext - wcur - cw*kc*rho*DeltaVal*phiS) + Thpihat*(thpinext - thpicur - cpi*rho*DeltaVal*Rval*psiS/sigpi^2) + Thmuhat*(thmunext - thmucur) + Dhat*(DeltaVal - rVal - gamma*wcur*phiSp/Sqrt[Ndim] + wcur*phiS/Sqrt[Ndim]) + Tauhat*(tauVal - bmuVal - thmucur*psiS/Sqrt[Mdim] + thpicur*psiS/Sqrt[Mdim]));
Skin = ii*(What*(wnext - wcur) + Thpihat*(thpinext - thpicur) + Thmuhat*(thmunext - thmucur) + Dhat*(DeltaVal - rVal) + Tauhat*(tauVal - bmuVal));
Jphi = ii*(-cw*kc*rho*DeltaVal*What + Dhat*wcur/Sqrt[Ndim]);
Jphip = ii*(-gamma*Dhat*wcur/Sqrt[Ndim]);
Jpsi = ii*(-cpi*rho*DeltaVal*Rval*Thpihat/sigpi^2 + Tauhat*(thpicur - thmucur)/Sqrt[Mdim]);
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phiS + Jphip*phiSp + Jpsi*psiS)]];
