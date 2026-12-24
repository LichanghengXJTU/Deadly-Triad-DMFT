tildePi = (1 - etapi*lam)*thetaPiCur + etapi*lam*thetaMuCur;
tildeMu = etamu*thetaPiCur + (1 - etamu)*thetaMuCur;
Jphi = imag*deltahat*wcur/Sqrt[Ndim] - imag*etaw*Ftr*rho*Delt*what/(Bbatch*Sqrt[Ndim]);
JphiPrime = -imag*gam*deltahat*wcur/Sqrt[Ndim];
Jpsi = imag*tauhat*(thetaPiCur - thetaMuCur)/Sqrt[Mdim] - imag*etapi*Ftr*rho*Delt*Rval*thetahatpi/(Bbatch*Sqrt[Mdim]*sigpi^2);
SkinNGQ = imag*what*(wnext - wcur) + imag*thetahatpi*(thetaPiNext - tildePi) + imag*thetahatmu*(thetaMuNext - tildeMu) + imag*Fhat*(Fnext - inext - gam*rho*Ftr) + imag*deltahat*(Delt - reward) + imag*tauhat*(tauval - bmu + bpi);
SfeatNGQ = Jphi*phi + JphiPrime*phiPrime + Jpsi*psi;
StotLHS = imag*what*(wnext - wcur - etaw*Ftr*rho*Delt*phi/(Bbatch*Sqrt[Ndim])) + imag*thetahatpi*(thetaPiNext - tildePi - etapi*Ftr*rho*Delt*Rval*psi/(Bbatch*Sqrt[Mdim]*sigpi^2)) + imag*thetahatmu*(thetaMuNext - tildeMu) + imag*Fhat*(Fnext - inext - gam*rho*Ftr) + imag*deltahat*(Delt - reward - gam*wcur*phiPrime/Sqrt[Ndim] + wcur*phi/Sqrt[Ndim]) + imag*tauhat*(tauval - (bmu - bpi) - (thetaMuCur - thetaPiCur)*psi/Sqrt[Mdim]);
AssertZero["ngq_step03_fourier_trace_split", Simplify[StotLHS - (SkinNGQ + SfeatNGQ)]];
