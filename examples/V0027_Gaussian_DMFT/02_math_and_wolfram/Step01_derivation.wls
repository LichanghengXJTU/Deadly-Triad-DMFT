DeclarePositive["sigpi", "sigmu"];
phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun;
phaseJ0 = phaseJ /. {Jw -> 0, Jpi -> 0, Jmu -> 0};
Z0 = Exp[I*phaseJ0];
AssertZero["step01_zero_source_norm", Simplify[Z0 - 1]];
Ract = tau + sigmu*xi;
logCompact = -Ract^2/(2*sigpi^2) + xi^2/2;
logExpanded = -tau^2/(2*sigpi^2) - (sigmu/sigpi^2)*tau*xi + (1/2)*(1 - sigmu^2/sigpi^2)*xi^2;
AssertZero["step01_rho_exponent_split", Simplify[logCompact - logExpanded]];
