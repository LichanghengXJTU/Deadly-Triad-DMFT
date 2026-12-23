DeclarePositive["sigpi", "sigmu"];
phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun;
Zphase = Exp[phaseJ];
Z0 = Zphase /. {Jw -> 0, Jpi -> 0, Jmu -> 0};
AssertZero["step01_zero_source_norm", Simplify[Z0 - 1]];
Ract = tau + sigmu*xi;
logcompact = -Ract^2/(2*sigpi^2) + xi^2/2;
logexpanded = -tau^2/(2*sigpi^2) - (sigmu*tau*xi)/sigpi^2 + xi^2/2 - (sigmu^2*xi^2)/(2*sigpi^2);
AssertZero["step01_rho_exponent_split", Simplify[logcompact - logexpanded]];
