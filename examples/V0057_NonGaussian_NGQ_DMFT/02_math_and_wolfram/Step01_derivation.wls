pNext0 = p0*p00 + p1*(1 - p11);
pNext1 = p0*(1 - p00) + p1*p11;
massNext = Expand[pNext0 + pNext1];
massCur = p0 + p1;
AssertZero["ngq_step01_markov_mass_conservation", Simplify[massNext - massCur]];
Zsrc = Exp[Jw*wn + Jpi*thpin + Jmu*thmun] /. {Jw -> 0, Jpi -> 0, Jmu -> 0};
AssertZero["ngq_step01_fgf_zero_norm", Simplify[Zsrc - 1]];
