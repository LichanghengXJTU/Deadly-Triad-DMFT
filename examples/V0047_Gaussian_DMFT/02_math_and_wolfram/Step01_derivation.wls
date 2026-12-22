phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun;
phaseZero = phaseJ /. {Jw -> 0, Jpi -> 0, Jmu -> 0};
gaussianWeight = Exp[-x^2/2]/Sqrt[2*Pi];
Z0 = Integrate[gaussianWeight*Exp[phaseZero], {x, -Infinity, Infinity}];
AssertZero["step01_zero_source_norm", Simplify[Z0 - 1]];
Ract = tau + sigmu*xi;
compactLog = -Ract^2/(2*sigpi^2) + xi^2/2;
expandedLog = -tau^2/(2*sigpi^2) - sigmu*tau*xi/sigpi^2 + (1 - sigmu^2/sigpi^2)*xi^2/2;
AssertZero["step01_rho_exponent_split", Simplify[compactLog - expandedLog]];
