FwTrace = kcTrace*Fcur*rhoB*Deltab;
FpiTrace = kaTrace*Fcur*rhoB*Deltab*rB/(sigpi^2);
StotLHS = iunit*(what*(wnext - wcur - (etaw/Bbatch)*FwTrace*phi/Sqrt[Ndim]) + thphat*(thpnext - thpcur - (etapi/Bbatch)*FpiTrace*psi/Sqrt[Mdim]) + thmhat*(thmnext - thmcur) + Deltahat*(Deltab - rB - gammaD*wcur*phip/Sqrt[Ndim] + wcur*phi/Sqrt[Ndim]) + Tauhat*(taub - bmu - thmcur*psi/Sqrt[Mdim] + thpcur*psi/Sqrt[Mdim]) + FhatField*(Fnext - inext - gammaD*rhoB*Fcur));
SkinNGQ = iunit*(what*(wnext - wcur) + thphat*(thpnext - thpcur) + thmhat*(thmnext - thmcur) + Deltahat*(Deltab - rB) + Tauhat*(taub - bmu) + FhatField*(Fnext - inext - gammaD*rhoB*Fcur));
JphiB = iunit*(Deltahat*wcur - (etaw/Bbatch)*FwTrace*what)/Sqrt[Ndim];
JphipB = -iunit*gammaD*Deltahat*wcur/Sqrt[Ndim];
JpsiB = iunit*(Tauhat*(thpcur - thmcur) - (etapi/Bbatch)*FpiTrace*thphat)/Sqrt[Mdim];
SfeatNGQ = JphiB*phi + JphipB*phip + JpsiB*psi;
AssertZero["ngq_step03_fourier_trace_split", Simplify[StotLHS - (SkinNGQ + SfeatNGQ)]];
