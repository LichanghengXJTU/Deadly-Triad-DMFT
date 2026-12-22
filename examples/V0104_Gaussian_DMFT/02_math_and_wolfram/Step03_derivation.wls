Feta = inS + gamma*rho*fls - flsp;
Jphi = -Xhatw*cw*fls*rho*Deltal + hatDelta*wN*invSN;
Jphip = -hatDelta*gamma*wN*invSN;
Jpsi = -Xhatpi*cpi*ka*rho*Deltal*Rl/sigpi2 + hattau*(thN - thmuN)*invSM + hatR*thN*invSM - fhats*invSM*Xneta;
Jpsip = -Xhateta*ceta*Feta - fhat*invSM*Xneta;
Skin = Xhatw*(wNext - wN) + Xhatpi*(thNext - thN) + Xhatmu*(thmuNext - thmuN) + Xhateta*(Xnexteta - Xneta) + hatDelta*(Deltal - r) + hattau*(taul - bmu) + hatR*(Rl - aact) + fhats*(fls - 1) + fhat*(flsp - 1) + Jw*wN + Jpi*thN + Jmu*thmuN + Jeta*Xneta;
SfourierLHS = Xhatw*(wNext - wN - cw*fls*rho*Deltal*phis) + Xhatpi*(thNext - thN - cpi*ka*rho*Deltal*Rl*psis/sigpi2) + Xhatmu*(thmuNext - thmuN) + Xhateta*(Xnexteta - Xneta - ceta*Feta*psisp) + hatDelta*(Deltal - r - gamma*wN*phisp*invSN + wN*phis*invSN) + hattau*(taul - bmu - thmuN*psis*invSM + thN*psis*invSM) + hatR*(Rl - aact + thN*psis*invSM) + fhats*(fls - (1 + invSM*Xneta*psis)) + fhat*(flsp - (1 + invSM*Xneta*psisp)) + Jw*wN + Jpi*thN + Jmu*thmuN + Jeta*Xneta;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis + Jpsip*psisp)]];
