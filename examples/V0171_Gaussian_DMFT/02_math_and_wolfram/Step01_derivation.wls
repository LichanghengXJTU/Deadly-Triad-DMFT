phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun + Jeta*etan;
JzeroPhase = phaseJ /. {Jw -> 0, Jpi -> 0, Jmu -> 0, Jeta -> 0};
Z0 = Exp[JzeroPhase];
AssertZero["step01_zero_source_norm", Simplify[Z0 - 1]];
Ract = tau + sigmu*xi;
logRatioCompact = -Ract^2/(2*sigpi^2) + xi^2/2;
logRatioExpanded = -tau^2/(2*sigpi^2) + (1/2)*(1 - sigmu^2/sigpi^2)*xi^2 - (tau*sigmu/sigpi^2)*xi;
AssertZero["step01_rho_exponent_split", Simplify[logRatioCompact - logRatioExpanded]];
