Gw = rho*Delta;
Gpi = rho*Delta*Ract/sigpi^2;
baseWeighted = kc*Fcur*Gw + ka*feta*Gpi;
factoredWeighted = rho*Delta*(kc*Fcur + ka*feta*Ract/sigpi^2);
AssertZero["ngq_step02_trace_force_factorization", Simplify[baseWeighted - factoredWeighted]];
AssertZero["ngq_step02_kesten_recursion_step", Simplify[(inext + gamma*rho*Fcur)^2 - (inext^2 + 2*gamma*inext*rho*Fcur + gamma^2*rho^2*Fcur^2)]];
