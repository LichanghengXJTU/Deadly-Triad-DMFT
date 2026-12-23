DeclarePositive["rho", "sigpi", "Ftre", "fstar", "gamma"];
Gw = rho*Delta;
Gpi = rho*Delta*Ract/sigpi^2;
Fw = Ftre*Gw;
Fpi = fstar*Gpi;
TraceForceProduct = sigpi^2*Fw*Fpi - Ftre*fstar*rho^2*Delta^2*Ract;
AssertZero["ngq_step02_trace_force_factorization", Simplify[TraceForceProduct]];
KestenStep = Expand[(inext + gamma*rho*Fcur)^2 - (inext^2 + 2*gamma*inext*rho*Fcur + gamma^2*rho^2*Fcur^2)];
AssertZero["ngq_step02_kesten_recursion_step", KestenStep];
