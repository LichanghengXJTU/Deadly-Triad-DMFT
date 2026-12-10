phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun;
Zsrc = Exp[phaseJ];
Z0 = Zsrc /. {Jw -> 0, Jpi -> 0, Jmu -> 0};
AssertZero["step01_zero_source_norm", Simplify[Z0 - 1]];
Ract = tau + sigmu*xi;
compact = -Ract^2/(2*sigpi^2) + xi^2/2;
expanded = -tau^2/(2*sigpi^2) - (sigmu*tau/sigpi^2)*xi + (1/2)*(1 - sigmu^2/sigpi^2)*xi^2;
AssertZero["step01_rho_exponent_split", Simplify[compact - expanded]];
