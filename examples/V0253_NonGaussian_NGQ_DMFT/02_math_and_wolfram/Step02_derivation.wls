DeclarePositive["rho", "sigpi"];
Delta = rt + gamma*Vnext - Vcur;
Gw = rho*Delta;
Gpi = rho*Delta*Ract/sigpi^2;
Fwexp = ft*rho*rt + ft*rho*gamma*Vnext - ft*rho*Vcur;
Fpiexp = Fcur*rho*Ract*rt/sigpi^2 + Fcur*rho*Ract*gamma*Vnext/sigpi^2 - Fcur*rho*Ract*Vcur/sigpi^2;
AssertZero["ngq_step02_trace_force_factorization", Expand[(Fwexp - ft*Gw) + sigpi^2*(Fpiexp - Fcur*Gpi)]];
Fnext = inext + gamma*rho*Fcur;
AssertZero["ngq_step02_kesten_recursion_step", Expand[Fnext^2 - (inext^2 + 2*gamma*inext*rho*Fcur + gamma^2*rho^2*Fcur^2)]];
