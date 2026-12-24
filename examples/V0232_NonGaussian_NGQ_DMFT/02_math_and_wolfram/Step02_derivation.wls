Gwbase = rho*Deltaval;
Gpibase = rho*Deltaval*Ract/sigpi^2;
AssertZero["ngq_step02_trace_force_factorization", Simplify[(Fcur*rho*Deltaval + fstar*rho*Deltaval*Ract/sigpi^2) - (Fcur*Gwbase + fstar*Gpibase)]];
AssertZero["ngq_step02_kesten_recursion_step", Expand[(inext + gamma*rho*Fcur)^2 - (inext^2 + 2*gamma*inext*rho*Fcur + gamma^2*rho^2*Fcur^2)]];
