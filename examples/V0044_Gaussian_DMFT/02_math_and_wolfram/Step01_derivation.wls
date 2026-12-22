DeclarePositive["sigpi", "sigmu"];
phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun;
AtJzero = phaseJ /. {Jw -> 0, Jpi -> 0, Jmu -> 0};
Z0 = Exp[AtJzero];
AssertZero["step01_zero_source_norm", Simplify[Z0 - 1]];
Ract = tau + sigmu*xi;
logRatioCompact = -Ract^2/(2*sigpi^2) + xi^2/2;
logRatioExpanded = -tau^2/(2*sigpi^2) - (sigmu/sigpi^2)*tau*xi + (sigpi^2 - sigmu^2)/(2*sigpi^2)*xi^2;
AssertZero["step01_rho_exponent_split", Simplify[logRatioCompact - logRatioExpanded]];
