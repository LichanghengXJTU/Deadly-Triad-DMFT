sourceExp = Exp[Jw*wn + Jpi*thpin + Jmu*thmun];
sourceExpZero = sourceExp /. {Jw -> 0, Jpi -> 0, Jmu -> 0};
pNext0 = p0*p00 + p1*(1 - p11);
pNext1 = p0*(1 - p00) + p1*p11;
AssertZero["ngq_step01_markov_mass_conservation", Expand[(pNext0 + pNext1) - (p0 + p1)]];
pathMass = pNext0 + pNext1;
refMass = p0 + p1;
Zzero = sourceExpZero*pathMass/refMass;
AssertZero["ngq_step01_fgf_zero_norm", Simplify[Zzero - 1]];
