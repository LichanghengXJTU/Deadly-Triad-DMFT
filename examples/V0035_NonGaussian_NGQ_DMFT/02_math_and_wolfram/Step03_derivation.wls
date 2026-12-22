DeclarePositive["gamma", "rho", "Ndim", "Mdim", "Bbatch", "sigpi", "etaw", "etapi"];
StotLHS = What*(Wnext - Wcur) - (etaw/(Bbatch*Sqrt[Ndim]))*What*Ftr*rho*DeltaVar*phi + Thetapihat*(ThetapiNext - ThetapiCur) - (etapi/(Bbatch*Sqrt[Mdim]))*Thetapihat*Ftr*rho*DeltaVar*Ract/sigpi^2*psi + Thetamuhat*(ThetamuNext - ThetamuCur) + Fhat*(Fnext - inext - gamma*rho*Ftr) + Deltahat*(DeltaVar - rval - gamma*Wcur*phip/Sqrt[Ndim] + Wcur*phi/Sqrt[Ndim]) + tauhat*(tauVar - bmu + (ThetapiCur - ThetamuCur)*psi/Sqrt[Mdim]) + Rhat*(Ract - aval + ThetapiCur*psi/Sqrt[Mdim]);
Jphi = Deltahat*Wcur - (etaw/Bbatch)*What*Ftr*rho*DeltaVar;
Jphip = -gamma*Deltahat*Wcur;
Jpsi = -(etapi/Bbatch)*Thetapihat*Ftr*rho*DeltaVar*Ract/sigpi^2 + tauhat*(ThetapiCur - ThetamuCur) + Rhat*ThetapiCur;
SkinNGQ = What*(Wnext - Wcur) + Thetapihat*(ThetapiNext - ThetapiCur) + Thetamuhat*(ThetamuNext - ThetamuCur) + Fhat*(Fnext - inext - gamma*rho*Ftr) + Deltahat*(DeltaVar - rval) + tauhat*(tauVar - bmu) + Rhat*(Ract - aval);
SfeatNGQ = Jphi*phi/Sqrt[Ndim] + Jphip*phip/Sqrt[Ndim] + Jpsi*psi/Sqrt[Mdim];
AssertZero["ngq_step03_fourier_trace_split", Expand[StotLHS - (SkinNGQ + SfeatNGQ)]];
