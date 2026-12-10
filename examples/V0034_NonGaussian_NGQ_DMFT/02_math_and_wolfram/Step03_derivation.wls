FhatTerm = Fhat*Fnext - Fhat*inext - gamma*Fhat*rho*Fcur;
StotLHS = Jw*w + Jpi*thetapi + Jmu*thetamu + JF*Fcur + Fhat*(Fnext - inext - gamma*rho*Fcur) + Dhat*(Delta - reward - gamma*w*phip/Sqrt[Ndim] + w*phi/Sqrt[Ndim]) + tauhat*(tau - bmu + bpi + thetapi*psi/Sqrt[Mdim] - thetamu*psi/Sqrt[Mdim]) + what*(wnext - w - etaw*Fcur*rho*Delta*phi/(Bbatch*Sqrt[Ndim])) + thetapihat*(thetapiNext - thetapi - etapi*fstar*rho*Delta*Ract*psi/(Bbatch*Sqrt[Mdim]*sigpi^2)) + thetamuhat*(thetamuNext - thetamu);
SkinNGQ = Jw*w + Jpi*thetapi + Jmu*thetamu + JF*Fcur + FhatTerm + Dhat*(Delta - reward) + tauhat*(tau - bmu + bpi) + what*(wnext - w) + thetapihat*(thetapiNext - thetapi) + thetamuhat*(thetamuNext - thetamu);
Jphi = Dhat*w/Sqrt[Ndim] - what*etaw*Fcur*rho*Delta/(Bbatch*Sqrt[Ndim]);
Jphip = -Dhat*gamma*w/Sqrt[Ndim];
Jpsi = tauhat*(thetapi - thetamu)/Sqrt[Mdim] - thetapihat*etapi*fstar*rho*Delta*Ract/(Bbatch*Sqrt[Mdim]*sigpi^2);
SfeatNGQ = Jphi*phi + Jphip*phip + Jpsi*psi;
splitDiff = Expand[StotLHS - (SkinNGQ + SfeatNGQ)];
AssertZero["ngq_step03_fourier_trace_split", Simplify[splitDiff]];
