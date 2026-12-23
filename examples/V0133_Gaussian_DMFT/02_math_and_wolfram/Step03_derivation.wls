SfourierLHS = whatn*(wNext - w - cw*rhob*Delta*phis) + thetapihat*(thetapiNext - thetapi - cpi*rhob*Delta*R*psis/sigpi^2) + thetamuhat*(thetamuNext - thetamu - etamu*(thetapi - thetamu)) + DeltaHat*(Delta - rb - gamma*w*phisp*invsqrtN + w*phis*invsqrtN) + tauHat*(tau - bmuN + (thetapi - thetamu)*psis*invsqrtM) + RHat*(R - ab + thetapi*psis*invsqrtM);
Jphi = DeltaHat*w*invsqrtN - cw*rhob*Delta*whatn;
Jphip = -gamma*DeltaHat*w*invsqrtN;
Jpsi = -cpi*rhob*Delta*R*thetapihat/sigpi^2 + tauHat*(thetapi - thetamu)*invsqrtM + RHat*thetapi*invsqrtM;
Skin = whatn*(wNext - w) + thetapihat*(thetapiNext - thetapi) + thetamuhat*(thetamuNext - thetamu - etamu*(thetapi - thetamu)) + DeltaHat*(Delta - rb) + tauHat*(tau - bmuN) + RHat*(R - ab);
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
