cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
Ract = sigmu*xi - taun;
SfourierLHS = Xhatw*(wnext - wn) + Xhatpi*(tpinext - tpin) + Xhatmu*(tmunext - tmun) - cw*Xhatw*k0s*rho*Deltan*phis - cpi*Xhatpi*rho*Deltan*Ract*psis/sigpi^2 + XhatDelta*(Deltan - rstep - gamm*wn*phisp/Sqrt[Ndim] + wn*phis/Sqrt[Ndim]) + Xhattau*(taun - tmun*psis/Sqrt[Mdim] + tpin*psis/Sqrt[Mdim]);
Skin = Xhatw*(wnext - wn) + Xhatpi*(tpinext - tpin) + Xhatmu*(tmunext - tmun) + XhatDelta*(Deltan - rstep) + Xhattau*taun;
Jphi = XhatDelta*wn/Sqrt[Ndim] - cw*k0s*rho*Deltan*Xhatw;
Jphip = -gamm*XhatDelta*wn/Sqrt[Ndim];
Jpsi = Xhattau*(tpin - tmun)/Sqrt[Mdim] - cpi*rho*Deltan*Ract*Xhatpi/sigpi^2;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
