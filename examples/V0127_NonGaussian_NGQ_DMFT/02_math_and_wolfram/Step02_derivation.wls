DeclarePositive["rho", "sigpi", "Fcur", "feta"];
Gw = rho*Deltaval;
Gpi = rho*Deltaval*Ract/sigpi^2;
Fw = Fcur*rho*Deltaval;
Fpi = feta*rho*Deltaval*Ract/sigpi^2;
AssertZero["ngq_step02_trace_force_factorization", Expand[(Fcur*Gw - Fw) + (feta*Gpi - Fpi)]];
KestenExpanded = inext^2 + 2*gamma*inext*rho*Fcur + gamma^2*rho^2*Fcur^2;
AssertZero["ngq_step02_kesten_recursion_step", Expand[(inext + gamma*rho*Fcur)^2 - KestenExpanded]];
