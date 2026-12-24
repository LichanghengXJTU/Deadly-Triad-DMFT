DeclarePositive["Bbatch", "Ndim", "Mdim", "sigpi", "etaw", "etapi", "etamu", "lam", "gamma", "k0s"];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
SfourierLHS = what*(wnext - wcur) - cw*what*rhoVal*dField*phis + thetapih*(thetapiNext - thetapiCur - etapi*lam*(thetamuCur - thetapiCur)) - cpi*thetapih*k0s*rhoVal*dField*ract*psis/sigpi^2 + thetamuh*(thetamuNext - thetamuCur - etamu*(thetapiCur - thetamuCur)) + dtHat*(dField - reward - (gamma*wcur*phisp - wcur*phis)/Sqrt[Ndim]) + tauHat*(tauField + bpiCur - bmuCur - (thetamuCur - thetapiCur)*psis/Sqrt[Mdim]);
Jphi = dtHat*wcur/Sqrt[Ndim] - cw*rhoVal*dField*what;
Jphip = -gamma*dtHat*wcur/Sqrt[Ndim];
Jpsi = -tauHat*(thetamuCur - thetapiCur)/Sqrt[Mdim] - cpi*k0s*rhoVal*dField*ract*thetapih/sigpi^2;
Skin = what*(wnext - wcur) + thetapih*(thetapiNext - thetapiCur - etapi*lam*(thetamuCur - thetapiCur)) + thetamuh*(thetamuNext - thetamuCur - etamu*(thetapiCur - thetamuCur)) + dtHat*(dField - reward) + tauHat*(tauField + bpiCur - bmuCur);
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
