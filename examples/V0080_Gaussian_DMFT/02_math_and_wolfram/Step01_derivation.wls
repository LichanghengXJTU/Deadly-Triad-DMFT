DeclarePositive["sigpi", "sigmu", "Lval"];
phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun + Jeta*etan;
Zsrc = Exp[phaseJ] /. {Jw -> 0, Jpi -> 0, Jmu -> 0, Jeta -> 0};
AssertZero["step01_zero_source_norm", Zsrc - 1];
epsmix = 1/4;
piPdf = (1/sigpi)*Exp[-Ract^2/(2*sigpi^2)];
mu0Pdf = (1/sigmu)*Exp[-(Ract - tauval)^2/(2*sigmu^2)];
Lratio = (sigmu/sigpi)*Exp[-Ract^2/(2*sigpi^2) + (Ract - tauval)^2/(2*sigmu^2)];
AssertZero["step01_mixture_rho_rational_and_4_3_bound", FullSimplify[(piPdf/((1 - epsmix)*piPdf + epsmix*mu0Pdf) - Lratio/((1 - epsmix)*Lratio + epsmix)) + ((1/(1 - epsmix) - Lval/((1 - epsmix)*Lval + epsmix)) - epsmix/((1 - epsmix)*((1 - epsmix)*Lval + epsmix))) + (1/(1 - epsmix) - 4/3)]];
