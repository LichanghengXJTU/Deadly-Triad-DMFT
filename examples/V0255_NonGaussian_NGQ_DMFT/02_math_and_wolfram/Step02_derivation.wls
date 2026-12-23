DeclarePositive["sigpi"];
Gw = rho*Delta;
Gpi = rho*Delta*Ract/sigpi^2;
FwForce = Fcur*rho*Delta*phiCrit;
FpiForce = rho*Delta*Ract*psiAct/sigpi^2;
FwFactored = Fcur*Gw*phiCrit;
FpiFactored = Gpi*psiAct;
AssertZero["ngq_step02_trace_force_factorization", Simplify[sigpi^2*(FwForce + FpiForce) - sigpi^2*(FwFactored + FpiFactored)]];
AssertZero["ngq_step02_kesten_recursion_step", Simplify[(inext + gamma*rho*Fcur)^2 - (inext^2 + 2*gamma*inext*rho*Fcur + gamma^2*rho^2*Fcur^2)]];
