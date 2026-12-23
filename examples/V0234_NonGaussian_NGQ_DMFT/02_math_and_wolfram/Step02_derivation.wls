gw = rho*Delta;
gpi = rho*Delta*Ract/sigpi^2;
fwtrace = Fcur*rho*Delta;
fpitrace = feta*rho*Delta*Ract/sigpi^2;
AssertZero["ngq_step02_trace_force_factorization", Simplify[fwtrace - Fcur*gw + sigpi^2*(fpitrace - feta*gpi)]];
knext = inext + gamma*rho*Fcur;
ksquare = inext^2 + 2*gamma*inext*rho*Fcur + gamma^2*rho^2*Fcur^2;
AssertZero["ngq_step02_kesten_recursion_step", Expand[knext^2 - ksquare]];
