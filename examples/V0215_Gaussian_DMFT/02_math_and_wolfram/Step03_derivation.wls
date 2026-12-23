DeclarePositive["Ndim", "Mdim", "sigpi", "gammapos", "rho", "cw", "cpi"];
SfourierLHS = I*Xhatw*(wnext - wn - cw*rho*Delta*phis) + I*Xhatpi*(thpiNext - (1 - etapi*lam)*thpi - etapi*lam*thmu - cpi*rho*Delta*Ract*psis/sigpi^2) + I*Xhatmu*(thmuNext - etamu*thpi - (1 - etamu)*thmu) + I*Dhat*(Delta - rlocal + wn*phis/Sqrt[Ndim] - gammapos*wn*phisp/Sqrt[Ndim]) + I*That*(tau - (bmun - bpin) - (thmu - thpi)*psis/Sqrt[Mdim]);
Skin = I*Xhatw*(wnext - wn) + I*Xhatpi*(thpiNext - (1 - etapi*lam)*thpi - etapi*lam*thmu) + I*Xhatmu*(thmuNext - etamu*thpi - (1 - etamu)*thmu) + I*Dhat*(Delta - rlocal) + I*That*(tau - (bmun - bpin));
Jphi = I*Dhat*wn/Sqrt[Ndim] - I*cw*rho*Delta*Xhatw;
Jphip = -I*gammapos*Dhat*wn/Sqrt[Ndim];
Jpsi = -I*That*(thmu - thpi)/Sqrt[Mdim] - I*cpi*rho*Delta*Ract*Xhatpi/sigpi^2;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
