DeclarePositive["Ndim", "Mdim", "sigpi"];
SfourierLHS = ii*(Xhatw*(XwNext - Xw - cw*kc*rho*Delta*phis) + Xhatp*(XpNext - Xp - cpi*fstar*rho*Delta*R*psis/sigpi^2) + Xhatm*(XmNext - Xm - etamu*(Xp - Xm)) + Deltahat*(Delta - ((wR - Xw)*phis + gamma*Xw*phisp)/Sqrt[Ndim]) + tauhat*(tau - base - Xm*psis/Sqrt[Mdim] + Xp*psis/Sqrt[Mdim]));
Skin = ii*(Xhatw*(XwNext - Xw) + Xhatp*(XpNext - Xp) + Xhatm*(XmNext - Xm) - Xhatm*etamu*(Xp - Xm) + Deltahat*Delta + tauhat*tau - tauhat*base);
Jphi = -ii*(cw*kc*rho*Delta*Xhatw + Deltahat*(wR - Xw)/Sqrt[Ndim]);
Jphip = -ii*gamma*Deltahat*Xw/Sqrt[Ndim];
Jpsi = ii*(tauhat*(Xp - Xm)/Sqrt[Mdim] - cpi*fstar*rho*Delta*R*Xhatp/sigpi^2);
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
