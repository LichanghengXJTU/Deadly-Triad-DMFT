phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun;
Zsource = Exp[phaseJ];
Zzero = Zsource /. {Jw -> 0, Jpi -> 0, Jmu -> 0};
AssertZero["step01_zero_source_norm", Simplify[Zzero - 1]];
Ract = tau + sigmu*xi;
LogRhoCompact = -Ract^2/(2*sigpi^2) + xi^2/2;
LogRhoExpanded = -(tau^2 + 2*tau*sigmu*xi + sigmu^2*xi^2)/(2*sigpi^2) + xi^2/2;
AssertZero["step01_rho_exponent_split", Simplify[LogRhoCompact - LogRhoExpanded]];
