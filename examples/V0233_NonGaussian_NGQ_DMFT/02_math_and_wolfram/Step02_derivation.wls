DeclarePositive["rho", "Delta", "Ftr", "sigpi", "gamma"];
GVec = {{rho*Delta}, {rho*Delta*Ract/(sigpi^2)}};
Fdirect = {{Ftr*rho*Delta}, {Ftr*rho*Delta*Ract/(sigpi^2)}};
Fscaled = Ftr*GVec;
AssertZero["ngq_step02_trace_force_factorization", Simplify[Fdirect - Fscaled]];
lhsKesten = (inext + gamma*rho*Fcur)^2;
rhsKesten = inext^2 + 2*gamma*inext*rho*Fcur + gamma^2*rho^2*Fcur^2;
AssertZero["ngq_step02_kesten_recursion_step", Expand[lhsKesten - rhsKesten]];
