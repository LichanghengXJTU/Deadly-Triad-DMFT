DeclarePositive["Bbatch", "Ndim", "Mdim", "etaw", "etapi", "sigpival", "rhoval", "fstarval", "gammaval", "Ftrval", "Deltaval"];
StotLHS = Whatval*(wnext - wcur - (etaw/Bbatch)*fstarval*rhoval*Deltaval*phiCur/Sqrt[Ndim]) + Phatval*(thetapiNext - thetapiCur - (etapi/Bbatch)*Ftrval*rhoval*Deltaval*Ractval/(sigpival^2)*psiCur/Sqrt[Mdim]) + Muhatval*(thetamuNext - thetamuCur) + Dhatval*(Deltaval - rval - gammaval*wcur*phiNext/Sqrt[Ndim] + wcur*phiCur/Sqrt[Ndim]) + Thatval*(tauval - bmuval - (thetamuCur - thetapiCur)*psiCur/Sqrt[Mdim]) + Fhatval*(Fnextval - inextval - gammaval*rhoval*Ftrval);
SkinNGQ = Whatval*(wnext - wcur) + Phatval*(thetapiNext - thetapiCur) + Muhatval*(thetamuNext - thetamuCur) + Dhatval*(Deltaval - rval) + Thatval*(tauval - bmuval) + Fhatval*(Fnextval - inextval - gammaval*rhoval*Ftrval);
Jphi = Dhatval*wcur - (etaw/Bbatch)*fstarval*rhoval*Deltaval*Whatval;
Jphiprime = -gammaval*Dhatval*wcur;
Jpsi = -Thatval*(thetamuCur - thetapiCur) - (etapi/Bbatch)*Ftrval*rhoval*Deltaval*Ractval/(sigpival^2)*Phatval;
SfeatNGQ = Jphi*phiCur/Sqrt[Ndim] + Jphiprime*phiNext/Sqrt[Ndim] + Jpsi*psiCur/Sqrt[Mdim];
AssertZero["ngq_step03_fourier_trace_split", Expand[StotLHS - (SkinNGQ + SfeatNGQ)]];
