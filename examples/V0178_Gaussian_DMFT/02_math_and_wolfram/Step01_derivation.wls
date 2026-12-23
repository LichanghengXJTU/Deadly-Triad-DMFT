phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun + Jeta*etan;
phaseJzero = phaseJ /. {Jw -> 0, Jpi -> 0, Jmu -> 0, Jeta -> 0};
Z0 = Exp[I*phaseJzero];
AssertZero["step01_zero_source_norm", Simplify[Z0 - 1]];
Ract = tau + sigmu*xi;
compactQuad = -Ract^2/(2*sigpi^2) + xi^2/2;
expandedQuad = -tau^2/(2*sigpi^2) - sigmu*tau*xi/sigpi^2 + xi^2/2 - sigmu^2*xi^2/(2*sigpi^2);
AssertZero["step01_rho_exponent_split", Expand[compactQuad - expandedQuad]];
