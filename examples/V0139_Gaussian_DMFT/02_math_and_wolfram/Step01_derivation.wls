phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun;
phaseJzero = phaseJ /. {Jw -> 0, Jpi -> 0, Jmu -> 0};
Z0 = Exp[phaseJzero];
AssertZero["step01_zero_source_norm", Simplify[Z0 - 1]];
Ract = tau + sigmu*xi;
logcompact = -Ract^2/(2*sigpi^2) + xi^2/2;
logexpanded = -tau^2/(2*sigpi^2) - (sigmu*tau/sigpi^2)*xi - ((sigmu^2/sigpi^2 - 1)/2)*xi^2;
AssertZero["step01_rho_exponent_split", Simplify[logcompact - logexpanded]];
