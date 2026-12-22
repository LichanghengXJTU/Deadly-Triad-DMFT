forceCommon = (k0*rho*Delta*sigpi^2 + Fcur*rho*Delta*Ract)/sigpi^2;
forceBase = k0*(rho*Delta) + Fcur*(rho*Delta*Ract/sigpi^2);
AssertZero["ngq_step02_trace_force_factorization", Simplify[forceCommon - forceBase]];
kestenExpanded = inext^2 + 2*inext*gamma*rho*Fcur + gamma^2*rho^2*Fcur^2;
AssertZero["ngq_step02_kesten_recursion_step", Simplify[(inext + gamma*rho*Fcur)^2 - kestenExpanded]];
