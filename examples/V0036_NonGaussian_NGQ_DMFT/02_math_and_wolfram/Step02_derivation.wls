DeclarePositive["rhoVal", "DeltaVal", "sigpi", "Fcur", "feta", "Ract"];
FwMod = Fcur*Gw;
FpiMod = feta*Gpi;
ForceDiff = FwMod - Fcur*rhoVal*DeltaVal + FpiMod - feta*rhoVal*DeltaVal*Ract/sigpi^2;
ForceSub = ForceDiff /. {Gw -> rhoVal*DeltaVal, Gpi -> rhoVal*DeltaVal*Ract/sigpi^2};
AssertZero["ngq_step02_trace_force_factorization", Simplify[ForceSub]];
AssertZero["ngq_step02_kesten_recursion_step", Expand[(inext + gamm*rhoK*Fcur)^2 - (inext^2 + 2*gamm*inext*rhoK*Fcur + gamm^2*rhoK^2*Fcur^2)]];
