DeclarePositive["sigpi", "sigmu"];
phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun + Jeta*etan;
ZJ = Exp[phaseJ];
Zzero = ZJ /. {Jw -> 0, Jpi -> 0, Jmu -> 0, Jeta -> 0};
AssertZero["step01_zero_source_norm", Simplify[Zzero - 1]];
Ract = tau + sigmu*xi;
logRatioCompact = -Ract^2/(2*sigpi^2) + (Ract - tau)^2/(2*sigmu^2);
logRatioSplit = -tau^2/(2*sigpi^2) - (tau*sigmu*xi)/sigpi^2 - (sigmu^2*xi^2)/(2*sigpi^2) + xi^2/2;
AssertZero["step01_rho_exponent_split", Simplify[logRatioCompact - logRatioSplit]];
