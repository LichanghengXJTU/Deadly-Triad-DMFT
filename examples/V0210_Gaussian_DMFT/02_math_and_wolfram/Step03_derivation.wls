SfourierLHS = hatw*(wNext - w - cw*rho*Delta*fstar*phiS) + hattp*(tpNext - (1 - etapilam)*tp - etapilam*tm - cpi*fS*rho*Delta*R*psiS/sigpi2) + hattm*(tmNext - etamu*tp - (1 - etamu)*tm) + hateta*(etaNext - eta - ceta*(ioccSp + gamma*rho*fS - fSp)*psiSp) + hatDelta*(Delta - r - (gamma*w*phiSp - w*phiS)/Sqrt[Ndim]) + hatTau*(tau - bmu - tm*psiS/Sqrt[Mdim] + bpi + tp*psiS/Sqrt[Mdim]) + hatfS*(fS - 1 - eta*psiS/Sqrt[Mdim]) + hatfSp*(fSp - 1 - eta*psiSp/Sqrt[Mdim]);
Skin = hatw*(wNext - w) + hattp*(tpNext - (1 - etapilam)*tp - etapilam*tm) + hattm*(tmNext - etamu*tp - (1 - etamu)*tm) + hateta*(etaNext - eta) + hatDelta*(Delta - r) + hatTau*(tau - bmu + bpi) + hatfS*(fS - 1) + hatfSp*(fSp - 1);
Jphi = -cw*rho*Delta*fstar*hatw + hatDelta*w/Sqrt[Ndim];
Jphip = -gamma*hatDelta*w/Sqrt[Ndim];
Jpsi = -cpi*fS*rho*Delta*R*hattp/sigpi2 + hatTau*(tp - tm)/Sqrt[Mdim] - hatfS*eta/Sqrt[Mdim];
Jpsip = -ceta*(ioccSp + gamma*rho*fS - fSp)*hateta - hatfSp*eta/Sqrt[Mdim];
SfourierRHS = Skin + Jphi*phiS + Jphip*phiSp + Jpsi*psiS + Jpsip*psiSp;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - SfourierRHS]];
