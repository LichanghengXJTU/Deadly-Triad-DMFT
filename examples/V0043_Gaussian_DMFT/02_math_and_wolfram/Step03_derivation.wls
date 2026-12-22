SfourierLHS = Xhatw*(wnext - wn - cw*rhob*Deltab*phis) + Xhatpi*(thpnext - thpn - cpi*k0val*rhob*Deltab*Ract*psis/sigpi2) + Xhatmu*(thmnext - thmn) + XhatD*(Deltab - rn + wn*phis/Sqrt[Ndim] - gammatd*wn*phisp/Sqrt[Ndim]) + Xhattau*(taub - bmuv - (thmn - thpn)*psis/Sqrt[Mdim]);
Skin = Xhatw*(wnext - wn) + Xhatpi*(thpnext - thpn) + Xhatmu*(thmnext - thmn) + XhatD*(Deltab - rn) + Xhattau*(taub - bmuv);
Jphi = -cw*rhob*Deltab*Xhatw + XhatD*wn/Sqrt[Ndim];
Jphip = -gammatd*XhatD*wn/Sqrt[Ndim];
Jpsi = -cpi*k0val*rhob*Deltab*Ract*Xhatpi/sigpi2 + Xhattau*(thpn - thmn)/Sqrt[Mdim];
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
