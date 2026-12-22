DeclarePositive["Ndim", "Mdim", "sigpi"];
SfourierLHS = Xhatw*(Xnextw - Xw - cw*kc*rho*Delta*phis) + Xhatpi*(Xnextpi - Xpi - cpi*ka*rho*Delta*Ract*psis/sigpi^2) + Xhatmu*(Xnextmu - Xmu) + XhatDelta*(Delta - r - gamma*Xw*phisp/Sqrt[Ndim] + Xw*phis/Sqrt[Ndim]) + Xhattau*(tau - bmu - Xthetamu*psis/Sqrt[Mdim] + Xthetapi*psis/Sqrt[Mdim]);
Skin = Xhatw*(Xnextw - Xw) + Xhatpi*(Xnextpi - Xpi) + Xhatmu*(Xnextmu - Xmu) + XhatDelta*(Delta - r) + Xhattau*(tau - bmu);
Jphi = -cw*kc*rho*Delta*Xhatw + XhatDelta*Xw/Sqrt[Ndim];
Jphip = -gamma*XhatDelta*Xw/Sqrt[Ndim];
Jpsi = -Xhatpi*cpi*ka*rho*Delta*Ract/sigpi^2 + Xhattau*(Xthetapi - Xthetamu)/Sqrt[Mdim];
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
