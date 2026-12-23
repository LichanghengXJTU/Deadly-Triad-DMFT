DeclarePositive["sigmu", "sigpi"];
phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun;
phaseJ0 = phaseJ /. {Jw -> 0, Jpi -> 0, Jmu -> 0};
Z0 = Exp[phaseJ0];
AssertZero["step01_zero_source_norm", Simplify[Z0 - 1]];
Ract = tau + sigmu*xi;
compact = -Ract^2/(2*sigpi^2) + xi^2/2;
expanded = -tau^2/(2*sigpi^2) - sigmu*tau*xi/sigpi^2 + (1/2 - sigmu^2/(2*sigpi^2))*xi^2;
AssertZero["step01_rho_exponent_split", Simplify[compact - expanded]];
