cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etap/(Bbatch*Sqrt[Mdim]);
SfourierLHS = Xhatw*(wnext - wn - cw*fstar*rho*Deltab*phis) + Xhatpi*(thpnext - (1 - etap*lambda)*thpn - etap*lambda*thmn - cpi*fstar*rho*Deltab*Rb*psis/sigpi^2) + Xhatmu*(thmnext - (1 - etamu)*thmn - etamu*thpn) + Xhatbpi*(bpnext - (1 - etap*lambda)*bpn - etap*lambda*bmn) + Xhatbmu*(bmnext - (1 - etamu)*bmn - etamu*bpn) + Deltahat*(Deltab - r - gamma*wn*phisp/Sqrt[Ndim] + wn*phis/Sqrt[Ndim]) + tauhat*(taub - (bmn - bpn) - (thmn - thpn)*psis/Sqrt[Mdim]);
Skin = Xhatw*(wnext - wn) + Xhatpi*(thpnext - (1 - etap*lambda)*thpn - etap*lambda*thmn) + Xhatmu*(thmnext - (1 - etamu)*thmn - etamu*thpn) + Xhatbpi*(bpnext - (1 - etap*lambda)*bpn - etap*lambda*bmn) + Xhatbmu*(bmnext - (1 - etamu)*bmn - etamu*bpn) + Deltahat*(Deltab - r) + tauhat*(taub - (bmn - bpn));
Jphi = Deltahat*wn/Sqrt[Ndim] - cw*fstar*rho*Deltab*Xhatw;
Jphip = -gamma*Deltahat*wn/Sqrt[Ndim];
Jpsi = tauhat*(thpn - thmn)/Sqrt[Mdim] - cpi*fstar*rho*Deltab*Rb*Xhatpi/sigpi^2;
SfourierRHS = Skin + Jphi*phis + Jphip*phisp + Jpsi*psis;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - SfourierRHS]];
