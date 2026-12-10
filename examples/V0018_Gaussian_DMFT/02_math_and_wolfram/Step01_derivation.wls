phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun;
sourceExp = Exp[phaseJ];
Z0 = sourceExp /. {Jw -> 0, Jpi -> 0, Jmu -> 0};
AssertZero["step01_zero_source_norm", Simplify[Z0 - 1]];
Ract = tau + sigmu*xi;
logleft = -Ract^2/(2*sigpi^2) + xi^2/2;
logright = -tau^2/(2*sigpi^2) - sigmu*tau*xi/sigpi^2 + (sigpi^2 - sigmu^2)*xi^2/(2*sigpi^2);
AssertZero["step01_rho_exponent_split", Simplify[logleft - logright]];
