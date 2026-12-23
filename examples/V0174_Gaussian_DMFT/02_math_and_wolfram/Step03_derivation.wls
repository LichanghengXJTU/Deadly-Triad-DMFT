DeclarePositive["Ndim", "Mdim", "sigpi", "cw", "cpi"];
SfourierLHS = hatW*(wnext - w) + hatThpi*(thpinext - thpi) + hatThmu*(thmunext - thmu - etaMu*(thpi - thmu)) + hatDelta*(deltab - rval - gam*w*phisp/Sqrt[Ndim] + w*phis/Sqrt[Ndim]) + hatTau*(taub - bMuN - (thmu - thpi)*psis/Sqrt[Mdim]) - hatW*cw*rhos*deltab*phis - hatThpi*cpi*rhos*deltab*Ract*psis/sigpi^2;
Skin = hatW*(wnext - w) + hatThpi*(thpinext - thpi) + hatThmu*(thmunext - thmu - etaMu*(thpi - thmu)) + hatDelta*(deltab - rval) + hatTau*(taub - bMuN);
Jphi = hatDelta*w/Sqrt[Ndim] - cw*rhos*deltab*hatW;
Jphip = -gam*hatDelta*w/Sqrt[Ndim];
Jpsi = hatTau*(thpi - thmu)/Sqrt[Mdim] - cpi*rhos*deltab*Ract*hatThpi/sigpi^2;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
