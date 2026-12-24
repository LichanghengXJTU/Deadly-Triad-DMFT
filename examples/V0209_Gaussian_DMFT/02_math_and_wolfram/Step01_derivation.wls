DeclarePositive["sigmu", "sigpi"];
phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun;
phaseJzero = phaseJ /. {Jw -> 0, Jpi -> 0, Jmu -> 0};
Z0 = Integrate[Exp[-xi^2/2 + phaseJzero]/Sqrt[2*Pi], {xi, -Infinity, Infinity}];
AssertZero["step01_zero_source_norm", Simplify[Z0 - 1]];
Ract = tau + sigmu*xi;
compactLogQuad = -Ract^2/(2*sigpi^2) + xi^2/2;
expandedLogQuad = -tau^2/(2*sigpi^2) - sigmu*tau*xi/sigpi^2 + (1 - sigmu^2/sigpi^2)*xi^2/2;
AssertZero["step01_rho_exponent_split", Simplify[compactLogQuad - expandedLogQuad]];
