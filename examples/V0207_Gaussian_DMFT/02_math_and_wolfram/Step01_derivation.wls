DeclarePositive["sigpi", "sigmu"];
phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun;
phaseZero = phaseJ /. {Jw -> 0, Jpi -> 0, Jmu -> 0};
Z0 = Exp[phaseZero];
AssertZero["step01_zero_source_norm", Simplify[Z0 - 1]];
Ract = tau + sigmu*xi;
Ecompact = -Ract^2/(2*sigpi^2) + xi^2/2;
Eexpanded = xi^2*(1/2 - sigmu^2/(2*sigpi^2)) - tau*sigmu*xi/sigpi^2 - tau^2/(2*sigpi^2);
AssertZero["step01_rho_exponent_split", Simplify[Ecompact - Eexpanded]];
