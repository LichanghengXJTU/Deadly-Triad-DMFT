Gw = rho*Delta;
Gpi = rho*Delta*Ract/sigpi^2;
kc = Fcur;
ka = 1;
AssertZero["ngq_step02_trace_force_factorization", Simplify[testw*kc*Gw + testa*sigpi^2*ka*Gpi - (testw*Fcur*rho*Delta + testa*rho*Delta*Ract)]];
AssertZero["ngq_step02_kesten_recursion_step", Simplify[(inext + gamma*rho*Fcur)^2 - (inext^2 + 2*gamma*inext*rho*Fcur + gamma^2*rho^2*Fcur^2)]];
