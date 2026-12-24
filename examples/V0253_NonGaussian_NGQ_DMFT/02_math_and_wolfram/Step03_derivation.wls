StotLHS = DltHat*(Dlt - rt - gamma*w*phip/Sqrt[Ndim] + w*phi/Sqrt[Ndim]) + tauHat*(tau - bmu + bpi - (thetamu - thetapi)*psi/Sqrt[Mdim]) + Fhat*(Fnext - inext - gamma*rho*Ftr) + Fhat0*(Ftr - iinit) + wHat*(wnext - w - etaw*Fw*phi/(Bbatch*Sqrt[Ndim])) + piHat*(thetapiNext - (1 - etapi*lambda)*thetapi - etapi*lambda*thetamu - etapi*Fpi*psi/(Bbatch*Sqrt[Mdim])) + muHat*(thetamuNext - etamu*thetapi - (1 - etamu)*thetamu);
SkinNGQ = DltHat*(Dlt - rt) + tauHat*(tau - bmu + bpi) + Fhat*(Fnext - inext - gamma*rho*Ftr) + Fhat0*(Ftr - iinit) + wHat*(wnext - w) + piHat*(thetapiNext - (1 - etapi*lambda)*thetapi - etapi*lambda*thetamu) + muHat*(thetamuNext - etamu*thetapi - (1 - etamu)*thetamu);
JphiNGQ = DltHat*w/Sqrt[Ndim] - etaw*Fw*wHat/(Bbatch*Sqrt[Ndim]);
JphipNGQ = -gamma*DltHat*w/Sqrt[Ndim];
JpsiNGQ = tauHat*(thetapi - thetamu)/Sqrt[Mdim] - etapi*Fpi*piHat/(Bbatch*Sqrt[Mdim]);
SfeatNGQ = phi*JphiNGQ + phip*JphipNGQ + psi*JpsiNGQ;
AssertZero["ngq_step03_fourier_trace_split", Expand[StotLHS - (SkinNGQ + SfeatNGQ)]];
