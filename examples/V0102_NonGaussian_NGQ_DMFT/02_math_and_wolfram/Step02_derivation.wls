DeclarePositive["sigpi", "rho", "Delta", "Ract", "Fcur", "feta", "kcrit", "kact", "gamma", "inext"];
Gw = rho*Delta;
Gpi = rho*Delta*Ract/sigpi^2;
FwFac = kcrit*Fcur*Gw;
FpiFac = kact*feta*Gpi;
AssertZero["ngq_step02_trace_force_factorization", Simplify[(FwFac/Gw - kcrit*Fcur) + (FpiFac/Gpi - kact*feta)]];
LHSk = (inext + gamma*rho*Fcur)^2;
RHSk = inext^2 + 2*gamma*inext*rho*Fcur + gamma^2*rho^2*Fcur^2;
AssertZero["ngq_step02_kesten_recursion_step", Simplify[LHSk - RHSk]];
