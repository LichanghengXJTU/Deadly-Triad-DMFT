StotLHS = wh*(wnext - wcur - (etaw/Bbatch)*Ftr*rho*DeltaCur*phic/Sqrt[Ndim]) + thpih*(thetapiNext - (1 - etapi*lam)*thetapiCur - etapi*lam*thetamuCur - (etapi/Bbatch)*rho*DeltaCur*Rvar*psic/(sigpi^2*Sqrt[Mdim])) + thmuh*(thetamuNext - etamu*thetapiCur - (1 - etamu)*thetamuCur) + bhp*(bpnext - (1 - etapi*lam)*bpcur - etapi*lam*bmcur) + bhm*(bmnext - etamu*bpcur - (1 - etamu)*bmcur) + Dh*(DeltaCur - rval - gamma*wcur*phin/Sqrt[Ndim] + wcur*phic/Sqrt[Ndim]) + Tauh*(tauVar - (bmcur - bpcur) - (thetamuCur - thetapiCur)*psic/Sqrt[Mdim]) + Rh*(Rvar - acur + bpcur + thetapiCur*psic/Sqrt[Mdim]) + Fh*(Fnext - inext - gamma*rho*Ftr);
SkinNGQ = wh*(wnext - wcur) + thpih*(thetapiNext - (1 - etapi*lam)*thetapiCur - etapi*lam*thetamuCur) + thmuh*(thetamuNext - etamu*thetapiCur - (1 - etamu)*thetamuCur) + bhp*(bpnext - (1 - etapi*lam)*bpcur - etapi*lam*bmcur) + bhm*(bmnext - etamu*bpcur - (1 - etamu)*bmcur) + Dh*(DeltaCur - rval) + Tauh*(tauVar - (bmcur - bpcur)) + Rh*(Rvar - acur + bpcur) + Fh*(Fnext - inext - gamma*rho*Ftr);
Jphi = Dh*wcur - (etaw/Bbatch)*Ftr*rho*DeltaCur*wh;
Jphip = -gamma*Dh*wcur;
Jpsi = Tauh*(thetapiCur - thetamuCur) + Rh*thetapiCur - (etapi/Bbatch)*rho*DeltaCur*Rvar*thpih/sigpi^2;
SfeatNGQ = Jphi*phic/Sqrt[Ndim] + Jphip*phin/Sqrt[Ndim] + Jpsi*psic/Sqrt[Mdim];
AssertZero["ngq_step03_fourier_trace_split", Simplify[StotLHS - (SkinNGQ + SfeatNGQ)]];
