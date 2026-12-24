Gw = rho*Deltav;
Gpi = rho*Deltav*Ract/sigpi^2;
AssertZero["ngq_step02_trace_force_factorization", Simplify[Ftr*Gw + (1 + x/2)*Gpi - Ftr*rho*Deltav - rho*Deltav*Ract/sigpi^2 - (x/2)*rho*Deltav*Ract/sigpi^2]];
AssertZero["ngq_step02_kesten_recursion_step", Simplify[(inext + gamma*rho*Fcur)^2 - (inext^2 + 2*gamma*inext*rho*Fcur + gamma^2*rho^2*Fcur^2)]];
