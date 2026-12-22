phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun;
phaseZero = phaseJ /. {Jw -> 0, Jpi -> 0, Jmu -> 0};
Z0 = Exp[phaseZero];
AssertZero["step01_zero_source_norm", Simplify[Z0 - 1]];
Ract = tau + sigmu*xi;
logratio = -Ract^2/(2*sigpi^2) + xi^2/2;
logratioExpand = -tau^2/(2*sigpi^2) - (tau*sigmu/sigpi^2)*xi - sigmu^2*xi^2/(2*sigpi^2) + xi^2/2;
AssertZero["step01_rho_exponent_split", Simplify[logratio - logratioExpand]];
