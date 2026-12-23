DeclarePositive["Ndim", "Mdim", "Bbatch", "cw", "cpi", "etaMu", "gamma", "sigpi", "sigmu"];
SfourierLHS = ii*hatw*(wnext - wn - cw*fstar*rho*Delta*phis) + ii*hatpi*(thetaPiNext - thetaPi - cpi*fstar*rho*Delta*Ract*psis/sigpi^2) + ii*hatmu*(thetaMuNext - thetaMu - etaMu*(thetaPi - thetaMu)) + ii*hatDelta*(Delta - r - gamma*wn*phisp/Sqrt[Ndim] + wn*phis/Sqrt[Ndim]) + ii*hattau*(tau - mMuBase - thetaMu*psis/Sqrt[Mdim] + thetaPi*psis/Sqrt[Mdim]);
Skin = ii*hatw*(wnext - wn) + ii*hatpi*(thetaPiNext - thetaPi) + ii*hatmu*(thetaMuNext - thetaMu - etaMu*(thetaPi - thetaMu)) + ii*hatDelta*Delta + ii*hattau*tau - ii*hatDelta*r - ii*hattau*mMuBase;
Jphi = -ii*cw*fstar*rho*Delta*hatw + ii*hatDelta*wn/Sqrt[Ndim];
Jphip = -ii*gamma*hatDelta*wn/Sqrt[Ndim];
Jpsi = -ii*cpi*fstar*rho*Delta*Ract*hatpi/sigpi^2 + ii*hattau*(thetaPi - thetaMu)/Sqrt[Mdim];
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
