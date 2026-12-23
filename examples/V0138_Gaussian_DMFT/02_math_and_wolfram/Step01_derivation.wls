phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun;
Zsource = Exp[phaseJ];
Z0 = Zsource /. {Jw -> 0, Jpi -> 0, Jmu -> 0};
AssertZero["step01_zero_source_norm", Simplify[Z0 - 1]];
DeclarePositive["sigpi", "sigmu"];
Ract = tau + sigmu*xi;
logratioCompact = -Ract^2/(2*sigpi^2) + xi^2/2;
logratioExpanded = -tau^2/(2*sigpi^2) - sigmu*tau*xi/sigpi^2 + (1/2)*(1 - sigmu^2/sigpi^2)*xi^2;
AssertZero["step01_rho_exponent_split", Simplify[logratioCompact - logratioExpanded]];
