DeclarePositive["sigpi", "sigmu"];
phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun;
Z0 = Exp[phaseJ] /. {Jw -> 0, Jpi -> 0, Jmu -> 0};
AssertZero["step01_zero_source_norm", Simplify[Z0 - 1]];
Ract = tau + sigmu*xi;
compactLogRatio = -Ract^2/(2*sigpi^2) + xi^2/2;
expandedLogRatio = -(tau^2 + 2*tau*sigmu*xi + sigmu^2*xi^2)/(2*sigpi^2) + xi^2/2;
AssertZero["step01_rho_exponent_split", Simplify[compactLogRatio - expandedLogRatio]];
