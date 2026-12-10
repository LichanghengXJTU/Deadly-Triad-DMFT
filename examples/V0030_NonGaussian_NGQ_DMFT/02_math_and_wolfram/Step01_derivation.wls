pNext0 = p0*p00 + p1*(1 - p11);
pNext1 = p0*(1 - p00) + p1*p11;
massLhs = pNext0 + pNext1;
massRhs = p0 + p1;
AssertZero["ngq_step01_markov_mass_conservation", Simplify[massLhs - massRhs]];
sourceExp = Exp[Jw*wn + Jpi*thpin + Jmu*thmun];
Z0 = sourceExp /. {Jw -> 0, Jpi -> 0, Jmu -> 0};
Z0norm = Exp[0];
AssertZero["ngq_step01_fgf_zero_norm", Simplify[Z0 - Z0norm]];
