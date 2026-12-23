DeclarePositive["Ndim", "Mdim"];
DeclarePositive["sigpi"];
SfourierLHS = Xhatw*(wNext - wval - cw*kzero*rho*Deltaval*phis) + Xhatpi*(thetapiNext - thetapi - etapi*lam*(thetamu - thetapi) - cpi*fs*rho*Deltaval*Ract*psis/sigpi^2) + Xhatmu*(thetamuNext - thetamu - etamu*(thetapi - thetamu)) + Xhateta*(etavalNext - etaval - ceta*(iprime + gammaVal*rho*fs - fsp)*psisp) + DeltaHat*(Deltaval - rval - gammaVal*wval*phisp/Sqrt[Ndim] + wval*phis/Sqrt[Ndim]) + tauHat*(tauval - bmu + bpi + (thetapi - thetamu)*psis/Sqrt[Mdim]) + fhats*(fs - (1 + etaval*psis/Sqrt[Mdim])) + fhatsp*(fsp - (1 + etaval*psisp/Sqrt[Mdim]));
Skin = Xhatw*(wNext - wval) + Xhatpi*(thetapiNext - thetapi - etapi*lam*(thetamu - thetapi)) + Xhatmu*(thetamuNext - thetamu - etamu*(thetapi - thetamu)) + Xhateta*(etavalNext - etaval) + DeltaHat*(Deltaval - rval) + tauHat*(tauval - bmu + bpi) + fhats*(fs - 1) + fhatsp*(fsp - 1);
Jphi = DeltaHat*wval/Sqrt[Ndim] - cw*kzero*rho*Deltaval*Xhatw;
Jphip = -DeltaHat*gammaVal*wval/Sqrt[Ndim];
Jpsi = tauHat*(thetapi - thetamu)/Sqrt[Mdim] - fhats*etaval/Sqrt[Mdim] - cpi*fs*rho*Deltaval*Ract*Xhatpi/sigpi^2;
Jpsip = -fhatsp*etaval/Sqrt[Mdim] - ceta*(iprime + gammaVal*rho*fs - fsp)*Xhateta;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis + Jpsip*psisp)]];
