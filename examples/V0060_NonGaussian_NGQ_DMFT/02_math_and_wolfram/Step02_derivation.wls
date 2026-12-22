DeclarePositive["rho", "sigpi", "Fcur"];
Gw = rho*Delta;
Gpi = rho*Delta*Ract/sigpi^2;
kc = Fcur*rho*Delta;
ka = Fcur*rho*Delta*Ract/sigpi^2;
AssertZero["ngq_step02_trace_force_factorization", Simplify[(Fcur*Gw - kc)*sigpi^2 + (sigpi^2*Fcur*Gpi - sigpi^2*ka)]];
AssertZero["ngq_step02_kesten_recursion_step", Simplify[(inext + gamma*rho*Fcur)^2 - (inext^2 + 2*gamma*inext*rho*Fcur + gamma^2*rho^2*Fcur^2)]];
