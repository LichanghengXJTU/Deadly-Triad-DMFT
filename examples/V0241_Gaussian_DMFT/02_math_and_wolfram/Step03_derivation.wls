cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
etapilam = etapi*lambda;
SfourierLHS = wHat*(wnnext - wn - cw*rho*Delt*phis) + tpiHat*(tpinext - (1 - etapilam)*tpin - etapilam*tmun - cpi*k0s*rho*Delt*(Ract/sigpi^2)*psis) + tmuHat*(tmunext - etamu*tpin - (1 - etamu)*tmun) + Delhat*(Delt - rn - wn*(gamma*phisp - phis)/Sqrt[Ndim]) + tauhat*(taun - (bmun - bpin) - (tmun - tpin)*psis/Sqrt[Mdim]);
Skin = wHat*(wnnext - wn) + tpiHat*(tpinext - (1 - etapilam)*tpin - etapilam*tmun) + tmuHat*(tmunext - etamu*tpin - (1 - etamu)*tmun) + Delhat*(Delt - rn) + tauhat*(taun - (bmun - bpin));
Jphi = Delhat*wn/Sqrt[Ndim] - cw*rho*Delt*wHat;
Jphip = -gamma*Delhat*wn/Sqrt[Ndim];
Jpsi = tauhat*(tpin - tmun)/Sqrt[Mdim] - cpi*k0s*rho*Delt*Ract*tpiHat/sigpi^2;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
