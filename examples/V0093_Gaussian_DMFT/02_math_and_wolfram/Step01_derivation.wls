DeclarePositive["sigpi", "sigmu", "Lval"];
phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun;
Zsrc = Exp[phaseJ] /. {Jw -> 0, Jpi -> 0, Jmu -> 0};
AssertZero["step01_zero_source_norm", Zsrc - 1];
piPdf = (1/sigpi)*Exp[-Ract^2/(2*sigpi^2)];
mu0Pdf = (1/sigmu)*Exp[-(Ract - tau)^2/(2*sigmu^2)];
Lratio = (sigmu/sigpi)*Exp[-Ract^2/(2*sigpi^2) + (Ract - tau)^2/(2*sigmu^2)];
AssertZero["step01_mixture_rho_rational_and_4_3_bound", Simplify[piPdf/((1 - epsmix)*piPdf + epsmix*mu0Pdf) - Lratio/((1 - epsmix)*Lratio + epsmix)]];
AssertZero["step01_mixture_rho_rational_and_4_3_bound_ceiling", Simplify[(1/(1 - epsmix) - Lval/((1 - epsmix)*Lval + epsmix)) - epsmix/((1 - epsmix)*((1 - epsmix)*Lval + epsmix))]];
