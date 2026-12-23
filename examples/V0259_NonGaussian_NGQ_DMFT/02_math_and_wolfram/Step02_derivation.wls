Gw = rho*Delt;
Gpi = rho*Delt*Ract/sigpi^2;
TraceFw = Fcur*rho*Delt;
TraceFpi = feta*rho*Delt*Ract/sigpi^2;
AssertZero["ngq_step02_trace_force_factorization", Expand[(TraceFw - Fcur*Gw)^2 + (TraceFpi - feta*Gpi)^2]];
LHS = (inext + gamma*rho*Fcur)^2;
RHS = inext^2 + 2*gamma*inext*rho*Fcur + gamma^2*rho^2*Fcur^2;
AssertZero["ngq_step02_kesten_recursion_step", Expand[LHS - RHS]];
