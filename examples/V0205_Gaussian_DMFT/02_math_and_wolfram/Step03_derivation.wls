cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
ompi = 1 - etapilam;
SfourierLHS = Xhatw*(Xnextw - Xw - cw*kzero*rho*Deltan*phis) + Xhatpi*(Xnextpi - ompi*Xpi - etapilam*Xmu - cpi*fstar*rho*Deltan*Rn*psis/sigpi^2) + Xhatmu*(Xnextmu - etamu*Xpi - (1 - etamu)*Xmu) + Xhattau*(taun - bmu + bpi - (Xmu - Xpi)*psis/Sqrt[Mdim]) + XhatR*(Rn - actn + bpi + Xpi*psis/Sqrt[Mdim]) + XhatDelta*(Deltan - rewardn - Xw*(gammatr*phisp - phis)/Sqrt[Ndim]);
Skin = Xhatw*(Xnextw - Xw) + Xhatpi*(Xnextpi - ompi*Xpi - etapilam*Xmu) + Xhatmu*(Xnextmu - etamu*Xpi - (1 - etamu)*Xmu) + Xhattau*(taun - bmu + bpi) + XhatR*(Rn - actn + bpi) + XhatDelta*(Deltan - rewardn);
Jphi = XhatDelta*Xw/Sqrt[Ndim] - cw*kzero*rho*Deltan*Xhatw;
Jphip = -gammatr*XhatDelta*Xw/Sqrt[Ndim];
Jpsi = (XhatR*Xpi - Xhattau*(Xmu - Xpi))/Sqrt[Mdim] - cpi*fstar*rho*Deltan*Rn*Xhatpi/sigpi^2;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
