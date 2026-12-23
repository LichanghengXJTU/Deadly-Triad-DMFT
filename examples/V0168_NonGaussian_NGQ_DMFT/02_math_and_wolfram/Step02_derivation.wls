DeclarePositive["rho", "Delta", "Ract", "sigpi", "Femp", "feta"];
Gw = rho*Delta;
Gpi = rho*Delta*Ract/sigpi^2;
FwDirect = Femp*rho*Delta;
FwFactored = Femp*Gw;
FpiDirect = feta*rho*Delta*Ract/sigpi^2;
FpiFactored = feta*Gpi;
AssertZero["ngq_step02_trace_force_factorization", Simplify[(FwDirect + FpiDirect) - (FwFactored + FpiFactored)]];
AssertZero["ngq_step02_kesten_recursion_step", Expand[(iplus + gamma*rhoK*Fprev)^2 - (iplus^2 + 2*gamma*iplus*rhoK*Fprev + gamma^2*rhoK^2*Fprev^2)]];
