DeclarePositive["Ndim", "Mdim", "Bbatch", "sigpi", "etaw", "etapi"];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
SfourierLHS = what*(wnext - wn - cw*fstar*rhoVal*Deltaval*phiVal) + thpiHat*(thpiNext - thpiN - cpi*fstar*rhoVal*Deltaval*(Ract/sigpi^2)*psiVal) + thmuHat*(thmuNext - thmuN) + DeltaHat*(Deltaval - rval - gammaVal*wn*phispVal/Sqrt[Ndim] + wn*phiVal/Sqrt[Ndim]) + tauHat*(tauVal - bmu - thmuN*psiVal/Sqrt[Mdim] + thpiN*psiVal/Sqrt[Mdim]);
Skin = what*(wnext - wn) + thpiHat*(thpiNext - thpiN) + thmuHat*(thmuNext - thmuN) + DeltaHat*(Deltaval - rval) + tauHat*(tauVal - bmu);
Jphi = DeltaHat*wn/Sqrt[Ndim] - cw*fstar*rhoVal*Deltaval*what;
Jphip = -gammaVal*DeltaHat*wn/Sqrt[Ndim];
Jpsi = tauHat*(thpiN - thmuN)/Sqrt[Mdim] - cpi*fstar*rhoVal*Deltaval*(Ract/sigpi^2)*thpiHat;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phiVal + Jphip*phispVal + Jpsi*psiVal)]];
