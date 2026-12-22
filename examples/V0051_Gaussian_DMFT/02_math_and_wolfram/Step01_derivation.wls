phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun + Jeta*etan;
phaseZero = phaseJ /. {Jw -> 0, Jpi -> 0, Jmu -> 0, Jeta -> 0};
Zzero = Exp[phaseZero];
AssertZero["step01_zero_source_norm", Simplify[Zzero - 1]];
DeclarePositive["sigpi", "sigmu"];
Ract = tau + sigmu*xi;
logRatioCompact = -Ract^2/(2*sigpi^2) + xi^2/2;
logRatioExpanded = -tau^2/(2*sigpi^2) - sigmu*tau*xi/sigpi^2 + (sigpi^2 - sigmu^2)*xi^2/(2*sigpi^2);
AssertZero["step01_rho_exponent_split", Simplify[logRatioCompact - logRatioExpanded]];
