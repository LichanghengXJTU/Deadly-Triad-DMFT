DeclarePositive["sigpi", "Fcur", "gamma", "ucrit", "uact"];
BaseCrit = rho*Delta;
BaseAct = rho*Delta*Ract/sigpi^2;
TraceCrit = rho*(Delta + gamma) - rho*gamma;
TraceAct = Fcur*rho*Delta*Ract/(sigpi*Sqrt[sigpi^2]);
AssertZero["ngq_step02_trace_force_factorization", Simplify[ucrit*(TraceCrit - BaseCrit) + uact*(TraceAct - Fcur*BaseAct)]];
KestenSquare = (inext + gamma*rho*Fcur)*(inext + gamma*rho*Fcur);
KestenPoly = inext^2 + 2*gamma*inext*rho*Fcur + gamma^2*rho^2*Fcur^2;
AssertZero["ngq_step02_kesten_recursion_step", Simplify[KestenSquare - KestenPoly]];
