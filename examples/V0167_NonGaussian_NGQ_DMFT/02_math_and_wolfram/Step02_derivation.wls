Gwbase = rho*Delta;
Gpibase = rho*Delta*Ract/sigpi^2;
traceForceDist = alphac*Fcur*rho*Delta + alphapi*Fcur*rho*Delta*Ract/sigpi^2;
traceForceFact = Fcur*(alphac*Gwbase + alphapi*Gpibase);
AssertZero["ngq_step02_trace_force_factorization", Simplify[traceForceDist - traceForceFact]];
Fnext = inext + gamma*rho*Fcur;
Fnextsq = Fnext^2;
Fexpandmanual = inext^2 + 2*gamma*inext*rho*Fcur + gamma^2*rho^2*Fcur^2;
AssertZero["ngq_step02_kesten_recursion_step", Expand[Fnextsq - Fexpandmanual]];
