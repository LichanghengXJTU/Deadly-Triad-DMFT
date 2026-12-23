pNext0 = p0*p00 + p1*(1 - p11);
pNext1 = p0*(1 - p00) + p1*p11;
massDiff = (pNext0 + pNext1) - (p0 + p1);
AssertZero["ngq_step01_markov_mass_conservation", Expand[massDiff]];
Zsrc = Exp[Jw*wn + Jpi*thpin + Jmu*thmun] /. {Jw -> 0, Jpi -> 0, Jmu -> 0};
fgfDiff = Zsrc - 1;
AssertZero["ngq_step01_fgf_zero_norm", Simplify[fgfDiff]];
