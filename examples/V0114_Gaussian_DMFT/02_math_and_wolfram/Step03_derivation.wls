DeclarePositive["Ndim", "Mdim", "Bbatch", "sigpi", "gammaD", "cw", "cpi"];
SfourierLHS = hatw*(wnext - wcur - cw*hkc*hrho*Deltab*phis) + hatThPi*(ThPiNext - ThPiCur - cpi*hka*hrho*Deltab*(Ract/sigpi^2)*psis) + hatThMu*(ThMuNext - ThMuCur) + hatD*(Deltab - rB - gammaD*wcur*phisp/Sqrt[Ndim] + wcur*phis/Sqrt[Ndim]) + hatT*(taub - bmu - ThMuCur*psis/Sqrt[Mdim] + ThPiCur*psis/Sqrt[Mdim]);
Skin = hatw*(wnext - wcur) + hatThPi*(ThPiNext - ThPiCur) + hatThMu*(ThMuNext - ThMuCur) + hatD*(Deltab - rB) + hatT*(taub - bmu);
Jphi = -cw*hkc*hrho*Deltab*hatw + hatD*wcur/Sqrt[Ndim];
Jphip = -gammaD*hatD*wcur/Sqrt[Ndim];
Jpsi = -cpi*hka*hrho*Deltab*(Ract/sigpi^2)*hatThPi + hatT*(ThPiCur - ThMuCur)/Sqrt[Mdim];
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
