Gw = rho*Delta;
Gpi = rho*Delta*Ract/sigpi^2;
AssertZero["ngq_step02_trace_force_factorization", Expand[(Fcur*Gw + kzero*Gpi) - rho*Delta*(Fcur + kzero*Ract/sigpi^2)]];
AssertZero["ngq_step02_kesten_recursion_step", Expand[(inext + gamma*rho*Fcur)^2 - (inext^2 + 2*gamma*inext*rho*Fcur + gamma^2*rho^2*Fcur^2)]];
