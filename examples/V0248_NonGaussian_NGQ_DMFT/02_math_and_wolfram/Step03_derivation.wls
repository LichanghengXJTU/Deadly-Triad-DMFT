barGw = k0Val*rhoVal*DeltaVal*phiCur/(Bbatch*Sqrt[Ndim]);
barGpi = Ftr*rhoVal*DeltaVal*Ract*psiCur/(Bbatch*sigpi2*Sqrt[Mdim]);
StotLHS = What*(wNext - wCur - ew*barGw) + Tpihat*(tpiNext - tpiCur - ep*lamVal*(tmuCur - tpiCur) - ep*barGpi) + Tmuhat*(tmuNext - emu*tpiCur - (1 - emu)*tmuCur) + DeltaHat*(DeltaVal - rVal - gam*wCur*phiNext/Sqrt[Ndim] + wCur*phiCur/Sqrt[Ndim]) + TauHat*(tauVal - bmuVal + bpiVal - (tmuCur - tpiCur)*psiCur/Sqrt[Mdim]) + Fhat*(Fnext - inext - gam*rhoVal*Ftr) + FhatZero*(Fstart - iinit);
SkinNGQ = Fhat*(Fnext - inext - gam*rhoVal*Ftr) + FhatZero*(Fstart - iinit) + What*(wNext - wCur) + Tpihat*(tpiNext - tpiCur - ep*lamVal*(tmuCur - tpiCur)) + Tmuhat*(tmuNext - emu*tpiCur - (1 - emu)*tmuCur) + DeltaHat*(DeltaVal - rVal) + TauHat*(tauVal - bmuVal + bpiVal);
Jphi = (DeltaHat*wCur - ew/Bbatch*k0Val*rhoVal*DeltaVal*What)/Sqrt[Ndim];
Jphip = -gam*DeltaHat*wCur/Sqrt[Ndim];
Jpsi = (TauHat*(tpiCur - tmuCur) - ep/(Bbatch*sigpi2)*Ftr*rhoVal*DeltaVal*Ract*Tpihat)/Sqrt[Mdim];
SfeatNGQ = Jphi*phiCur + Jphip*phiNext + Jpsi*psiCur;
AssertZero["ngq_step03_fourier_trace_split", Simplify[Expand[StotLHS - (SkinNGQ + SfeatNGQ)]]];
