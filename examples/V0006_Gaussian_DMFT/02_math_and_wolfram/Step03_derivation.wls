cmu = 0;
Rres = tau + sigmu*xi;
SfourierLHS = ii*(Xhatw*(wnext - wn) + Xhatpi*(thpinext - thpin) + Xhatmu*(thmunext - thmun) + Jn*Xn) + ii*XhatDelta*(Delta - r - gamma*wn*phisp + wn*phis) + ii*XhatTau*(tau - thmun*psin + thpin*psin) - ii*cw*k0*rho*Delta*Xhatw*phis - ii*cpi*k0*rho*Delta*(Rres/sigpi^2)*Xhatpi*psin;
Skin = ii*(Xhatw*(wnext - wn) + Xhatpi*(thpinext - thpin) + Xhatmu*(thmunext - thmun) + Jn*Xn) + ii*XhatDelta*(Delta - r) + ii*XhatTau*tau;
Jphi = ii*(XhatDelta*wn - cw*k0*rho*Delta*Xhatw);
Jphip = -ii*gamma*XhatDelta*wn;
Jpsi = ii*(XhatTau*(thpin - thmun) - cpi*k0*rho*Delta*(Rres/sigpi^2)*Xhatpi);
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psin)]];
