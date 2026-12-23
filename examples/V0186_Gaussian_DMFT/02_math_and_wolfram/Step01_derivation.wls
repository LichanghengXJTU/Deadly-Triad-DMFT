phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun;
Zcompact = Exp[phaseJ];
Zfactored = Exp[Jw*wn]*Exp[Jpi*thpin]*Exp[Jmu*thmun];
Z0 = Zfactored /. {Jw -> 0, Jpi -> 0, Jmu -> 0};
AssertZero["step01_zero_source_norm", Simplify[Z0 - 1]];
Ract = tau + sigmu*xi;
logcompact = -Ract^2/(2*sigpi^2) + xi^2/2;
logexpanded = -tau^2/(2*sigpi^2) - tau*sigmu*xi/sigpi^2 - sigmu^2*xi^2/(2*sigpi^2) + xi^2/2;
AssertZero["step01_rho_exponent_split", Simplify[logcompact - logexpanded]];
