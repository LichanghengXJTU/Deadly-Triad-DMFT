DeclarePositive["sigpi", "gamma", "Bbatch", "etaw", "etapi", "etamu", "Ndim", "Mdim"];
Gact = Fcur*rho*Delta*Ract/sigpi^2;
StotLHS = Dhat*(Delta - reward + wphi/Sqrt[Ndim] - gamma*wphip/Sqrt[Ndim]) + That*(tau - bias + thetaPsi/Sqrt[Mdim]) + Fhat*(Fnext - iNext - gamma*rho*Fcur) + LamWParamDiff - (etaw/Bbatch)*rho*Delta*LamPhi/Sqrt[Ndim] + LamPiParamDiff - (etapi/Bbatch)*Gact*LamPiPsi/Sqrt[Mdim] + LamMuParamDiff - etamu*LamMuGap;
SkinNGQ = Dhat*(Delta - reward) + That*(tau - bias) + Fhat*(Fnext - iNext - gamma*rho*Fcur) + LamWParamDiff + LamPiParamDiff + LamMuParamDiff - etamu*LamMuGap;
SfeatNGQ = (Dhat*wphi - (etaw/Bbatch)*rho*Delta*LamPhi)/Sqrt[Ndim] + (-gamma*Dhat*wphip)/Sqrt[Ndim] + (That*thetaPsi - (etapi/Bbatch)*Gact*LamPiPsi)/Sqrt[Mdim];
AssertZero["ngq_step03_fourier_trace_split", Simplify[StotLHS - (SkinNGQ + SfeatNGQ)]];
