DeclarePositive["Ndim", "Mdim", "sigpi"];
SfourierLHS = Xhatw*(Xnextw - Xnw - cw*rhob*Deltab*phis) + Xhatpi*(Xnextpi - Xnpi - cpi*rhob*Deltab*Ract*psis/sigpi^2) + Xhatmu*(Xnextmu - Xnmu) + Dhat*(Deltab - rb - gamma*Xnw*phisp/Sqrt[Ndim] + Xnw*phis/Sqrt[Ndim]) + tauhat*(taub - bmu - Xnmu*psis/Sqrt[Mdim] + Xnpi*psis/Sqrt[Mdim]);
Skin = Xhatw*(Xnextw - Xnw) + Xhatpi*(Xnextpi - Xnpi) + Xhatmu*(Xnextmu - Xnmu) + Dhat*(Deltab - rb) + tauhat*(taub - bmu);
Jphi = -cw*rhob*Deltab*Xhatw + Dhat*Xnw/Sqrt[Ndim];
Jphip = -gamma*Dhat*Xnw/Sqrt[Ndim];
Jpsi = -cpi*rhob*Deltab*Ract*Xhatpi/sigpi^2 + tauhat*(Xnpi - Xnmu)/Sqrt[Mdim];
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
