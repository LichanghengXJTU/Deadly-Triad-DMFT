Gw = rho*Delta;
Gpi = rho*Delta*Ract/sigpi^2;
traceModulated = fstar*Gw + Ftr*Gpi;
factoredCombined = (fstar + Ftr*Ract/sigpi^2)*(rho*Delta);
AssertZero["ngq_step02_trace_force_factorization", Expand[traceModulated - factoredCombined]];
kestenSquare = (inext + gamma*rho*Fcur)^2;
kestenTerms = inext^2 + 2*gamma*inext*rho*Fcur + gamma^2*rho^2*Fcur^2;
AssertZero["ngq_step02_kesten_recursion_step", Expand[kestenSquare - kestenTerms]];
