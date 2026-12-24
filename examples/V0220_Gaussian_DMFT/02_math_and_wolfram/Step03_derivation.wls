SfourierLHS = hatw*(wnext - wcur - cw*kzero*rho*Deltab*phis) + hatthpi*(thpinext - K11*thpicur - K12*thmucur - cpi*rho*Deltab*Ract*psis/sigpi^2) + hatthmu*(thmunext - K21*thpicur - K22*thmucur) + hatDelta*(Deltab - rb - gamma*wcur*phisp/Sqrt[Ndim] + wcur*phis/Sqrt[Ndim]) + hatTau*(taub - bmun + bpim - (thmucur - thpicur)*psis/Sqrt[Mdim]);
paramKin = hatw*(wnext - wcur) + hatthpi*(thpinext - K11*thpicur - K12*thmucur) + hatthmu*(thmunext - K21*thpicur - K22*thmucur);
localKin = hatDelta*(Deltab - rb) + hatTau*(taub - bmun + bpim);
Skin = paramKin + localKin;
Jphi = -cw*kzero*rho*Deltab*hatw + hatDelta*wcur/Sqrt[Ndim];
Jphip = -gamma*hatDelta*wcur/Sqrt[Ndim];
Jpsi = -cpi*rho*Deltab*Ract*hatthpi/sigpi^2 - hatTau*(thmucur - thpicur)/Sqrt[Mdim];
Ssplit = Skin + Jphi*phis + Jphip*phisp + Jpsi*psis;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - Ssplit]];
