DeclarePositive["sigpi", "sigmu"];
phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun + Jeta*etan;
phaseZero = phaseJ /. {Jw -> 0, Jpi -> 0, Jmu -> 0, Jeta -> 0};
Z0 = Exp[phaseZero];
AssertZero["step01_zero_source_norm", Simplify[Z0 - 1]];
Ract = tauval + sigmu*xi;
compactLog = -Ract^2/(2*sigpi^2) + xi^2/2;
expandedLog = -tauval^2/(2*sigpi^2) - sigmu*tauval*xi/sigpi^2 - sigmu^2*xi^2/(2*sigpi^2) + xi^2/2;
AssertZero["step01_rho_exponent_split", Simplify[compactLog - expandedLog]];
