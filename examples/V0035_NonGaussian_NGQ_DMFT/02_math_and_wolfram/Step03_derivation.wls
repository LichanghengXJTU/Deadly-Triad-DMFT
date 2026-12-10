DeclarePositive["gammar", "rhotr", "Ftr", "etaw", "etapi", "Ndim", "Mdim", "Bbatch"];
SkinNGQ = Expand[Fhat*(Fnext - inext - gammar*rhotr*Ftr) + Dhat*(Dtr - rstep) + tauhat*(tautr - bpi + bmu) + what*(wnext - wcur) + whatpi*(thetapiNext - thetapiCur) + whatmu*(thetamuNext - thetamuCur)];
Jphi = Dhat*wcrit - etaw*Fcurw*what/(Bbatch*Sqrt[Ndim]);
Jphip = -gammar*Dhat*wcrit;
Jpsi = -etapi*Fcurpi*whatpi/(Bbatch*Sqrt[Mdim]) + tauhat*(thetamu - thetapi)/Sqrt[Mdim];
SfeatNGQ = Expand[Jphi*phiv + Jphip*phipv + Jpsi*psiv];
StotLHS = Expand[Fhat*(Fnext - inext - gammar*rhotr*Ftr) + Dhat*(Dtr - rstep) + tauhat*(tautr - bpi + bmu) + what*(wnext - wcur) + whatpi*(thetapiNext - thetapiCur) + whatmu*(thetamuNext - thetamuCur) + (Dhat*wcrit - etaw*Fcurw*what/(Bbatch*Sqrt[Ndim]))*phiv + (-gammar*Dhat*wcrit)*phipv + (-etapi*Fcurpi*whatpi/(Bbatch*Sqrt[Mdim]) + tauhat*(thetamu - thetapi)/Sqrt[Mdim])*psiv];
AssertZero["ngq_step03_fourier_trace_split", Expand[StotLHS - (SkinNGQ + SfeatNGQ)]];
