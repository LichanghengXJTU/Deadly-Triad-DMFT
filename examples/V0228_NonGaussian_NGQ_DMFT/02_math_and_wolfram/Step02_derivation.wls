Gw = rhob*Deltab;
Gpi = rhob*Deltab*Ract/sigpi^2;
Fwmod = fstar*rhob*Deltab;
Fpimod = Fnb*rhob*Deltab*Ract/sigpi^2;
AssertZero["ngq_step02_trace_force_factorization", Simplify[(Fwmod - fstar*Gw) + (Fpimod - Fnb*Gpi)]];
LHSk = (inext + gamma*rhob*Fcur)^2;
RHSk = inext^2 + 2*gamma*inext*rhob*Fcur + gamma^2*rhob^2*Fcur^2;
AssertZero["ngq_step02_kesten_recursion_step", Expand[LHSk - RHSk]];
