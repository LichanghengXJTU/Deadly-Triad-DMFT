DeclarePositive["sigpi", "sigmu"];
AssertZero["ngq_step02_trace_force_factorization", Simplify[((Fcur*Gw - Fcur*rhoVal*DeltaVal) + (fetaVal*Gpi - fetaVal*rhoVal*DeltaVal*Ract/sigpi^2)) /. {Gw -> rhoVal*DeltaVal, Gpi -> rhoVal*DeltaVal*Ract/sigpi^2}]];
AssertZero["ngq_step02_kesten_recursion_step", Expand[(inext + gammaVal*rhoVal*Fcur)^2 - (inext^2 + 2*gammaVal*inext*rhoVal*Fcur + gammaVal^2*rhoVal^2*Fcur^2)]];
