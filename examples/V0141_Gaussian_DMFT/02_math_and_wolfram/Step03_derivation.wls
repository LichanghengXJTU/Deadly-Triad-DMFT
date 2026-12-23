DeclarePositive["Ndim", "Mdim", "gamma", "sigpi"];
SfourierLHS = ii*whatw*(wnext - w) + ii*whatpi*(thpnext - thpi) + ii*whatmu*(thmnext - thmu - etamu*(thpi - thmu)) + ii*whatDelta*(Delta - r + w*phis/Sqrt[Ndim] - gamma*w*phisp/Sqrt[Ndim]) + ii*whattau*(tau - bm - thmu*psis/Sqrt[Mdim] + thpi*psis/Sqrt[Mdim]) - ii*cw*whatw*fstar*rho*Delta*phis - ii*cpi*whatpi*rho*Delta*R*psis/sigpi^2;
Skin = ii*whatw*(wnext - w) + ii*whatpi*(thpnext - thpi) + ii*whatmu*(thmnext - thmu - etamu*(thpi - thmu)) + ii*whatDelta*(Delta - r) + ii*whattau*(tau - bm);
Jphi = ii*whatDelta*w/Sqrt[Ndim] - ii*cw*fstar*rho*Delta*whatw;
Jphip = -ii*gamma*whatDelta*w/Sqrt[Ndim];
Jpsi = ii*whattau*(thpi - thmu)/Sqrt[Mdim] - ii*cpi*whatpi*rho*Delta*R/sigpi^2;
RHS = Skin + Jphi*phis + Jphip*phisp + Jpsi*psis;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - RHS]];
