phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun;
Z0 = Exp[phaseJ] /. {Jw -> 0, Jpi -> 0, Jmu -> 0};
AssertZero["step01_zero_source_norm", Z0 - 1];
Ract = tau + sigmu*xi;
Lcompact = -Ract^2/(2*sigpi^2) + xi^2/2;
Lexp = -tau^2/(2*sigpi^2) - tau*sigmu*xi/sigpi^2 + xi^2*(sigpi^2 - sigmu^2)/(2*sigpi^2);
AssertZero["step01_rho_exponent_split", Simplify[Lcompact - Lexp]];
