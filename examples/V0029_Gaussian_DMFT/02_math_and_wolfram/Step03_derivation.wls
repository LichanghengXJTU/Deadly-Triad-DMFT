Rres = tau + sigmu*xi;
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
SfourierLHS = Jw*Xw + Jpi*Xpi + Jmu*Xmu + ii*Xhatw*(Xnextw - Xw - cw*fstar*rho*Deltab*phis) + ii*Xhatpi*(Xnextpi - Xpi - cpi*fstar*rho*Deltab*(Rres/sigpi^2)*psis) + ii*Xhatmu*(Xnextmu - Xmu) + ii*Dhat*(Deltab - (r + gamma*Xw*phisp/Sqrt[Ndim] - Xw*phis/Sqrt[Ndim])) + ii*Thhat*(tau - ((bmu - bpi) + (Xmu - Xpi)*psis/Sqrt[Mdim]));
Skin = Jw*Xw + Jpi*Xpi + Jmu*Xmu + ii*(Xhatw*(Xnextw - Xw) + Xhatpi*(Xnextpi - Xpi) + Xhatmu*(Xnextmu - Xmu)) + ii*Dhat*(Deltab - r) + ii*Thhat*(tau - (bmu - bpi));
Jphi = -ii*cw*fstar*rho*Deltab*Xhatw + ii*Dhat*Xw/Sqrt[Ndim];
Jphip = -ii*gamma*Dhat*Xw/Sqrt[Ndim];
Jpsi = -ii*cpi*fstar*rho*Deltab*(Rres/sigpi^2)*Xhatpi + ii*Thhat*(Xpi - Xmu)/Sqrt[Mdim];
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
