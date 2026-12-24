DeclarePositive["sigpi", "sigmu"];
phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun + Jeta*etan;
ZJ = Exp[phaseJ];
Z0 = ZJ /. {Jw -> 0, Jpi -> 0, Jmu -> 0, Jeta -> 0};
AssertZero["step01_zero_source_norm", Simplify[Z0 - 1]];
Ract = tau + sigmu*xi;
logRhoCompact = -Ract^2/(2*sigpi^2) + xi^2/2;
logRhoExpanded = -tau^2/(2*sigpi^2) - tau*sigmu*xi/sigpi^2 + xi^2*(1 - sigmu^2/sigpi^2)/2;
AssertZero["step01_rho_exponent_split", Simplify[logRhoCompact - logRhoExpanded]];
