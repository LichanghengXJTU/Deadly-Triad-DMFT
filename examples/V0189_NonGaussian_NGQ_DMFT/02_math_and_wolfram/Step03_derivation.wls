DeclarePositive["Ndim", "Mdim", "Bbatch", "sigpi"];
StotLHS = Wphat*(Wnext - Wcur - etaw*Fcur*rho*Deltab*phic/(Bbatch*Sqrt[Ndim])) + Phat*(Pnext - Pcur - etapi*rho*Deltab*Ract*psic/(Bbatch*Sqrt[Mdim]*sigpi^2)) + Muhat*(Munext - Mucur - etamu*(Pcur - Mucur)) + Fhat*(Fnext - inext - gamma*rho*Fcur) + Dhat*(Deltab - reward - gamma*Wcur*phinext/Sqrt[Ndim] + Wcur*phic/Sqrt[Ndim]) + Tauhat*(tau - baseline + (Pcur - Mucur)*psic/Sqrt[Mdim]);
SkinNGQ = Wphat*(Wnext - Wcur) + Phat*(Pnext - Pcur) + Muhat*(Munext - Mucur - etamu*(Pcur - Mucur)) + Fhat*(Fnext - inext - gamma*rho*Fcur) + Dhat*(Deltab - reward) + Tauhat*(tau - baseline);
SfeatNGQ = phic*(Dhat*Wcur/Sqrt[Ndim] - etaw*Wphat*Fcur*rho*Deltab/(Bbatch*Sqrt[Ndim])) - gamma*Dhat*Wcur*phinext/Sqrt[Ndim] + psic*(-etapi*Phat*rho*Deltab*Ract/(Bbatch*Sqrt[Mdim]*sigpi^2) + Tauhat*(Pcur - Mucur)/Sqrt[Mdim]);
AssertZero["ngq_step03_fourier_trace_split", Simplify[StotLHS - (SkinNGQ + SfeatNGQ)]];
