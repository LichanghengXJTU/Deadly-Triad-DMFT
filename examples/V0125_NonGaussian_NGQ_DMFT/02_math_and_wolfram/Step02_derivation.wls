DeclarePositive["rho","Delta","Ract","sigpi","fstar","Fcur","inext","gamma"];
GwBase = rho*Delta;
GpiBase = rho*Delta*Ract/sigpi^2;
FwTrace = Fcur*rho*Delta;
FpiTrace = fstar*rho*Delta*Ract/sigpi^2;
AssertZero["ngq_step02_trace_force_factorization", Together[(FwTrace - Fcur*GwBase)^2 + (FpiTrace - fstar*GpiBase)^2]];
FnextSq = (inext + gamma*rho*Fcur)^2;
FnextSqExpanded = inext^2 + 2*gamma*inext*rho*Fcur + gamma^2*rho^2*Fcur^2;
AssertZero["ngq_step02_kesten_recursion_step", Expand[FnextSq - FnextSqExpanded]];
