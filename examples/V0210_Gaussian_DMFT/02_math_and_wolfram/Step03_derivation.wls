SfourierLHS = Xhatw*(Xnextw - Xnw - cw*Fw*phis) + Xhatpi*(Xnextpi - Xnpi - etapi*lambda*(Xnmu - Xnpi) - cpi*Fpi*psis) + Xhatmu*(Xnextmu - Xnmu - etamu*(Xnpi - Xnmu)) + Xhateta*(Xnexteta - Xneta - ceta*Feta*psisp) + Dhat*(DeltaX - r - gamma*Xnw*phisp/Sqrt[Ndim] + Xnw*phis/Sqrt[Ndim]) + That*(tau - bmu - Xnmu*psis/Sqrt[Mdim] + bpi + Xnpi*psis/Sqrt[Mdim]) + FhatS*(fS - 1 - Xneta*psis/Sqrt[Mdim]) + FhatP*(fSp - 1 - Xneta*psisp/Sqrt[Mdim]);
Jphi = -cw*Fw*Xhatw + Dhat*Xnw/Sqrt[Ndim];
Jphip = -gamma*Dhat*Xnw/Sqrt[Ndim];
Jpsi = -cpi*Fpi*Xhatpi + That*(Xnpi - Xnmu)/Sqrt[Mdim] - FhatS*Xneta/Sqrt[Mdim];
Jpsip = -ceta*Feta*Xhateta - FhatP*Xneta/Sqrt[Mdim];
Skin = Xhatw*(Xnextw - Xnw) + Xhatpi*(Xnextpi - Xnpi - etapi*lambda*(Xnmu - Xnpi)) + Xhatmu*(Xnextmu - Xnmu - etamu*(Xnpi - Xnmu)) + Xhateta*(Xnexteta - Xneta) + Dhat*(DeltaX - r) + That*(tau - bmu + bpi) + FhatS*(fS - 1) + FhatP*(fSp - 1);
Ssplit = Skin + Jphi*phis + Jphip*phisp + Jpsi*psis + Jpsip*psisp;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - Ssplit]];
