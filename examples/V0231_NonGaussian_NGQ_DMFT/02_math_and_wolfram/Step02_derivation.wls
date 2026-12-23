Gw = rho*Delta;
Gpi = rho*Delta*Ract/sigpi^2;
ModForcesCombined = (Fcur*rho*Delta*sigpi^2 + k0*rho*Delta*Ract)/sigpi^2;
BaseForcesWeighted = Fcur*Gw + k0*Gpi;
AssertZero["ngq_step02_trace_force_factorization", Together[ModForcesCombined - BaseForcesWeighted]];
Fnext = inext + gamma*rho*Fcur;
SquareForm = Fnext^2;
ExpandedSum = inext^2 + 2*gamma*inext*rho*Fcur + gamma^2*rho^2*Fcur^2;
AssertZero["ngq_step02_kesten_recursion_step", Expand[SquareForm - ExpandedSum]];
