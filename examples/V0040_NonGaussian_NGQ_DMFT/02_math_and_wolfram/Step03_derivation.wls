DeclarePositive["Ndim", "Mdim", "Bbatch"];
StotLHS = Expand[Fhat*(Fnext - inext - gamma*rho*Ftr) + Dhat*(Dcur - rval - gamma*wcur*phinext/Sqrt[Ndim] + wcur*phicur/Sqrt[Ndim]) + Thhat*(taucur - (bp + thpicur*psicur/Sqrt[Mdim]) + (bm + thmucur*psicur/Sqrt[Mdim])) + what*(wnext - wcur - etaw/(Bbatch*Sqrt[Ndim])*feta*rho*Dcur*phicur) + thpihat*(thpinext - thpicur - etapi/(Bbatch*Sqrt[Mdim])*Ftr*rho*Dcur*Ract/sigpi^2*psicur) + thmuhat*(thmunext - thmucur) + etahat*(etanext - etacur - etaf/(Bbatch*Sqrt[Mdim])*(inext + gamma*rho*feta - fetanex)*psinext)];
SkinNGQ = Fhat*(Fnext - inext - gamma*rho*Ftr) + Dhat*(Dcur - rval) + Thhat*(taucur - bp + bm) + what*(wnext - wcur) + thpihat*(thpinext - thpicur) + thmuhat*(thmunext - thmucur) + etahat*(etanext - etacur);
Jphi = Dhat*wcur/Sqrt[Ndim] - etaw/(Bbatch*Sqrt[Ndim])*feta*rho*Dcur*what;
Jphip = -gamma*Dhat*wcur/Sqrt[Ndim];
Jpsi = -Thhat*(thpicur - thmucur)/Sqrt[Mdim] - etapi/(Bbatch*Sqrt[Mdim])*Ftr*rho*Dcur*Ract/sigpi^2*thpihat;
Jpsip = -etaf/(Bbatch*Sqrt[Mdim])*(inext + gamma*rho*feta - fetanex)*etahat;
SfeatNGQ = Jphi*phicur + Jphip*phinext + Jpsi*psicur + Jpsip*psinext;
AssertZero["ngq_step03_fourier_trace_split", Simplify[StotLHS - (SkinNGQ + SfeatNGQ)]];
