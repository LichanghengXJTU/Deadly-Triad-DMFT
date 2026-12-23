GwBase = rhob*Deltab;
GpiBase = rhob*Deltab*Ract/sigpi^2;
FwTrace = Fcur*(rhob*Deltab);
FpiUnit = (1*rhob*Deltab*Ract)/(sigpi*sigpi);
AssertZero["ngq_step02_trace_force_factorization", Simplify[(FwTrace - Fcur*GwBase)^2 + (FpiUnit - GpiBase)^2]];
FnextSq = (inext + gamma*rhok*Fk)^2;
FnextExpanded = inext^2 + 2*gamma*inext*rhok*Fk + gamma^2*rhok^2*Fk^2;
AssertZero["ngq_step02_kesten_recursion_step", Expand[FnextSq - FnextExpanded]];
