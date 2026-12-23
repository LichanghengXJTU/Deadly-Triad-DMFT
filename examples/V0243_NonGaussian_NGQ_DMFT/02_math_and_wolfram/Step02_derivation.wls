DeclarePositive["sigpi", "sigmu"];
rho = sigmu/sigpi*Exp[-Ract^2/(2*sigpi^2) + (Ract - tau)^2/(2*sigmu^2)];
Gw = rho*Deltatd;
Gpi = rho*Deltatd*Ract/sigpi^2;
Fw = 1*rho*Deltatd;
Fpi = Ftra*rho*Deltatd*Ract/sigpi^2;
forceBalance = sigpi^2*(Fw + Fpi) - (sigpi^2*Gw + Ftra*sigpi^2*Gpi);
AssertZero["ngq_step02_trace_force_factorization", FullSimplify[forceBalance]];
AssertZero["ngq_step02_kesten_recursion_step", Expand[(inext + gamma*rho*Fcur)^2 - (inext^2 + 2*gamma*inext*rho*Fcur + gamma^2*rho^2*Fcur^2)]];
