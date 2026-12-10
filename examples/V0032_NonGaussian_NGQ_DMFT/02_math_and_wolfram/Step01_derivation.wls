pNext0 = p0*p00 + p1*(1 - p11);
pNext1 = p0*(1 - p00) + p1*p11;
massNext = pNext0 + pNext1;
massAlternative = p0*(p00 + (1 - p00)) + p1*((1 - p11) + p11);
AssertZero["ngq_step01_markov_mass_conservation", Expand[massNext - massAlternative]];
sourceExponential = Exp[Jw*wn + Jpi*thpin + Jmu*thmun];
Z0 = sourceExponential /. {Jw -> 0, Jpi -> 0, Jmu -> 0};
normalizedPartition = (Exp[Jw*wn] /. {Jw -> 0, Jpi -> 0, Jmu -> 0})*(Exp[Jpi*thpin] /. {Jw -> 0, Jpi -> 0, Jmu -> 0})*(Exp[Jmu*thmun] /. {Jw -> 0, Jpi -> 0, Jmu -> 0});
AssertZero["ngq_step01_fgf_zero_norm", Simplify[Z0 - normalizedPartition]];
