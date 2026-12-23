cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etap/(Bbatch*Sqrt[Mdim]);
SfourierLHS = wnhat*(wnext - wn - cw*kzero*rhon*Deltan*phis) + thpihat*(thpinext - thpin - etap*lam*(thmun - thpin) - cpi*kzero*rhon*Deltan*(Ract/sigpi^2)*psis) + thmuhat*(thmunext - thmun - etamu*(thpin - thmun)) + Dhat*(Deltan - rstep - gamma*wn*phisp/Sqrt[Ndim] + wn*phis/Sqrt[Ndim]) + tauhat*(taun - (bmun - bpin) - (thmun - thpin)*psis/Sqrt[Mdim]);
Skin = wnhat*(wnext - wn) + thpihat*(thpinext - thpin - etap*lam*(thmun - thpin)) + thmuhat*(thmunext - thmun - etamu*(thpin - thmun)) + Dhat*(Deltan - rstep) + tauhat*(taun - (bmun - bpin));
Jphi = Dhat*wn/Sqrt[Ndim] - cw*kzero*rhon*Deltan*wnhat;
Jphip = -gamma*Dhat*wn/Sqrt[Ndim];
Jpsi = -cpi*kzero*rhon*Deltan*(Ract/sigpi^2)*thpihat - tauhat*(thmun - thpin)/Sqrt[Mdim];
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
