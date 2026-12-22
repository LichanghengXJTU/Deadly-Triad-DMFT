DeclarePositive["gamma", "rho", "etaw", "etapi", "Ndim", "Mdim", "Bbatch", "sigpi"];
Jphi = Dhat*w/Sqrt[Ndim] - etaw*Fcur*rho*Deltavar*hatw/(Bbatch*Sqrt[Ndim]);
Jphiprime = -gamma*Dhat*w/Sqrt[Ndim];
Jpsi = tauhat*(thetapi - thetamu)/Sqrt[Mdim] - etapi*kzero*rho*Deltavar*Ract*hatpi/(Bbatch*Sqrt[Mdim]*sigpi^2);
SkinNGQ = hatw*(wnext - w) + hatpi*(thetapiNext - thetapi) + hatmu*(thetamuNext - thetamu) + Fhat*(Fnext - inext - gamma*rho*Fcur) + Dhat*(Deltavar - reward) + tauhat*(tauvar - bmu);
SfeatNGQ = Jphi*phi + Jphiprime*phiprime + Jpsi*psi;
StotLHS = hatw*(wnext - w) - etaw*Fcur*rho*Deltavar*hatw*phi/(Bbatch*Sqrt[Ndim]) + hatpi*(thetapiNext - thetapi) - etapi*kzero*rho*Deltavar*Ract*hatpi*psi/(Bbatch*Sqrt[Mdim]*sigpi^2) + hatmu*(thetamuNext - thetamu) + Fhat*(Fnext - inext - gamma*rho*Fcur) + Dhat*(Deltavar - reward - gamma*w*phiprime/Sqrt[Ndim] + w*phi/Sqrt[Ndim]) + tauhat*(tauvar - bmu - (thetamu - thetapi)*psi/Sqrt[Mdim]);
AssertZero["ngq_step03_fourier_trace_split", Expand[StotLHS - (SkinNGQ + SfeatNGQ)]];
