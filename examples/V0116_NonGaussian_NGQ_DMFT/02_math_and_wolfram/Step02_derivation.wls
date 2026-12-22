DeclarePositive["rho", "Delta", "Ract", "sigpi", "k0", "Femp", "inext", "gamma", "Fcur"];
Gw = rho*Delta;
Gpi = rho*Delta*Ract/sigpi^2;
FwFactor = k0*Gw;
FpiFactor = Femp*Gpi;
AssertZero["ngq_step02_trace_force_factorization", Simplify[(FwFactor + FpiFactor) - (k0*rho*Delta + Femp*rho*Delta*Ract/sigpi^2)]];
AssertZero["ngq_step02_kesten_recursion_step", Expand[(inext + gamma*rho*Fcur)^2 - (inext^2 + 2*gamma*inext*rho*Fcur + gamma^2*rho^2*Fcur^2)]];
