pNext0 = p0*p00 + p1*(1 - p11);
pNext1 = p0*(1 - p00) + p1*p11;
AssertZero["ngq_step01_markov_mass_conservation", Simplify[(pNext0 + pNext1) - (p0 + p1)]];
sourceExp = Exp[Jw*wn + Jpi*thpin + Jmu*thmun];
Z0 = ((sourceExp /. {Jw -> 0, Jpi -> 0, Jmu -> 0})*(pNext0 + pNext1)) /. {p1 -> 1 - p0};
AssertZero["ngq_step01_fgf_zero_norm", Simplify[Z0 - 1]];
