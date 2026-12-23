DeclarePositive["Ndim", "Mdim", "Bbatch", "etaw", "etapi", "etamu", "gamma", "sigpi"];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
SfourierLHS = fourierI*(What*(wnext - wn - cw*Knb*rhonb*Deltanb*phis) + Phihat*(thpinext - thpin - cpi*Knb*rhonb*Deltanb*Ract*psis/sigpi^2) + Muhat*(thmunext - thmun - etamu*(thpin - thmun)) + Deltahat*(Deltanb - rnb - gamma*wn*phisp/Sqrt[Ndim] + wn*phis/Sqrt[Ndim]) + Tauhat*(taunb - bmutrack - thmun*psis/Sqrt[Mdim] + thpin*psis/Sqrt[Mdim]));
Skin = fourierI*(What*(wnext - wn) + Phihat*(thpinext - thpin) + Muhat*(thmunext - thmun - etamu*(thpin - thmun)) + Deltahat*(Deltanb - rnb) + Tauhat*(taunb - bmutrack));
Jphi = fourierI*(Deltahat*wn/Sqrt[Ndim] - cw*Knb*rhonb*Deltanb*What);
Jphip = fourierI*(-gamma*Deltahat*wn/Sqrt[Ndim]);
Jpsi = fourierI*(Tauhat*(thpin - thmun)/Sqrt[Mdim] - cpi*Knb*rhonb*Deltanb*Ract*Phihat/sigpi^2);
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
