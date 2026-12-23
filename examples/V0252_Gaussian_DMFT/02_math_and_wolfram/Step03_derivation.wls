DeclarePositive["Ndim", "Mdim", "Bbatch", "sigpi", "etaw", "etapi", "etamu"];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cp = etapi/(Bbatch*Sqrt[Mdim]);
SfourierLHS = jw*wn + jpi*pin + jmu*mun + Xhatw*(wnp - wn - cw*fstar*rhov*Deltav*phis) + Xhatpi*(pinp - (1 - etapi*lambda)*pin - etapi*lambda*mun - cp*fstar*rhov*Deltav*Rfield*psis/sigpi^2) + Xhatmu*(munp - (1 - etamu)*mun - etamu*pin) + Deltahat*(Deltav - rval - gamma*wn*phisp/Sqrt[Ndim] + wn*phis/Sqrt[Ndim]) + tauhat*(tauv - (bmu - bpi) - (mun - pin)*psis/Sqrt[Mdim]);
Skin = jw*wn + jpi*pin + jmu*mun + Xhatw*(wnp - wn) + Xhatpi*(pinp - (1 - etapi*lambda)*pin - etapi*lambda*mun) + Xhatmu*(munp - (1 - etamu)*mun - etamu*pin) + Deltahat*(Deltav - rval) + tauhat*(tauv - (bmu - bpi));
Jphi = Deltahat*wn/Sqrt[Ndim] - cw*fstar*rhov*Deltav*Xhatw;
Jphip = -gamma*Deltahat*wn/Sqrt[Ndim];
Jpsi = tauhat*(pin - mun)/Sqrt[Mdim] - cp*fstar*rhov*Deltav*Rfield*Xhatpi/sigpi^2;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
