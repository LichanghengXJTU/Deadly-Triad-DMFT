Gw = rho*Deltaval;
Gpi = rho*Deltaval*Ract/sigpi^2;
Fwmod = kzero*Gw;
Fpimod = Ftrace*Gpi;
Fwdirect = kzero*rho*Deltaval;
Fpidirect = Ftrace*rho*Deltaval*Ract/sigpi^2;
AssertZero["ngq_step02_trace_force_factorization", Simplify[(Fwmod + Fpimod) - (Fwdirect + Fpidirect)]];
Fnext = inext + gamma*rho*Fcur;
AssertZero["ngq_step02_kesten_recursion_step", Simplify[(inext + gamma*rho*Fcur)^2 - (inext^2 + 2*gamma*inext*rho*Fcur + gamma^2*rho^2*Fcur^2)]];
