DeclarePositive["sigpi", "Bbatch", "Ndim", "Mdim"];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
SfourierLHS = hatw*(wnext - wn - etaw*kcw*rho*Delta*phis/(Bbatch*Sqrt[Ndim])) + hatpi*(thpinext - (1 - etapi*lam)*thpi - etapi*lam*thmu - etapi*kca*rho*Delta*R*psis/(Bbatch*Sqrt[Mdim]*sigpi^2)) + hatmu*(thmunext - etamu*thpi - (1 - etamu)*thmu) + hatbpi*(bpinext - (1 - etapi*lam)*bpi - etapi*lam*bmu) + hatbmu*(bmunext - etamu*bpi - (1 - etamu)*bmu) + DeltaHat*(Delta - reward - gamma*wn*phipsp/Sqrt[Ndim] + wn*phis/Sqrt[Ndim]) + tauHat*(tau - bmu + bpi - (thmu - thpi)*psis/Sqrt[Mdim]);
Skin = hatw*(wnext - wn) + hatpi*(thpinext - (1 - etapi*lam)*thpi - etapi*lam*thmu) + hatmu*(thmunext - etamu*thpi - (1 - etamu)*thmu) + hatbpi*(bpinext - (1 - etapi*lam)*bpi - etapi*lam*bmu) + hatbmu*(bmunext - etamu*bpi - (1 - etamu)*bmu) + DeltaHat*(Delta - reward) + tauHat*(tau - bmu + bpi);
Jphi = DeltaHat*wn/Sqrt[Ndim] - cw*kcw*rho*Delta*hatw;
Jphip = -gamma*DeltaHat*wn/Sqrt[Ndim];
Jpsi = -cpi*kca*rho*Delta*R*hatpi/sigpi^2 - tauHat*(thmu - thpi)/Sqrt[Mdim];
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phipsp + Jpsi*psis)]];
