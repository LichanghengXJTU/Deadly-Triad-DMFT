SfourierLHS = imagUnit*hatw*(wnp1 - wn - cw*rhob*Deltab*phis) + imagUnit*hatpi*(pinp1 - (1 - etap*lam)*pin - etap*lam*mun - cp*rhob*Deltab*Ract*psis/sigpi^2) + imagUnit*hatmu*(munp1 - etamu*pin - (1 - etamu)*mun) + imagUnit*hatbpi*(bpinp1 - (1 - etap*lam)*bpin - etap*lam*bmun) + imagUnit*hatbmu*(bmunp1 - etamu*bpin - (1 - etamu)*bmun) + imagUnit*hatTau*(taub - (bmun - bpin) - (mun - pin)*psis*invSqrtM) + imagUnit*hatDelta*(Deltab - r - gam*wn*phisp*invSqrtN + wn*phis*invSqrtN);
Skin = imagUnit*hatw*(wnp1 - wn) + imagUnit*hatpi*(pinp1 - (1 - etap*lam)*pin - etap*lam*mun) + imagUnit*hatmu*(munp1 - etamu*pin - (1 - etamu)*mun) + imagUnit*hatbpi*(bpinp1 - (1 - etap*lam)*bpin - etap*lam*bmun) + imagUnit*hatbmu*(bmunp1 - etamu*bpin - (1 - etamu)*bmun) + imagUnit*hatTau*(taub - (bmun - bpin)) + imagUnit*hatDelta*(Deltab - r);
Jphi = imagUnit*(hatDelta*wn*invSqrtN - cw*hatw*rhob*Deltab);
Jphip = -imagUnit*gam*hatDelta*wn*invSqrtN;
Jpsi = -imagUnit*cp*hatpi*rhob*Deltab*Ract/sigpi^2 - imagUnit*hatTau*(mun - pin)*invSqrtM;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
