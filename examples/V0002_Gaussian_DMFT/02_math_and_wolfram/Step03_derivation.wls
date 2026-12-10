cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
SfourierLHS = Xhatw*(wnext - w - cw*rho*Delta*phis) + Xhatpi*(pinext - pi - cpi*kzero*rho*Delta*Rres*psis/sigpi^2) + Xhatmu*(munext - mu) + Dhat*(Delta - r - gamma*w*phisp/Sqrt[Ndim] + w*phis/Sqrt[Ndim]) + tauhat*(tau - pi*psis/Sqrt[Mdim] + mu*psis/Sqrt[Mdim]);
Skin = Xhatw*(wnext - w) + Xhatpi*(pinext - pi) + Xhatmu*(munext - mu) + Dhat*(Delta - r) + tauhat*tau;
Jphi = -Xhatw*cw*rho*Delta + Dhat*w/Sqrt[Ndim];
Jphip = -Dhat*gamma*w/Sqrt[Ndim];
Jpsi = -Xhatpi*cpi*kzero*rho*Delta*Rres/sigpi^2 - tauhat*pi/Sqrt[Mdim] + tauhat*mu/Sqrt[Mdim];
RHSfourier = Skin + Jphi*phis + Jphip*phisp + Jpsi*psis;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - RHSfourier]];
