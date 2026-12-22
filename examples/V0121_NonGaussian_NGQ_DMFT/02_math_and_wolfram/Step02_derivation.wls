DeclarePositive["fstarval", "Ftraceval", "rhoF", "Deltaval", "Ractval", "sigpi", "rhoK", "inextval", "gammaval", "fcurval"];
Gwval = rhoF*Deltaval;
Gpival = rhoF*Deltaval*Ractval/sigpi^2;
Fwval = fstarval*rhoF*Deltaval;
Fpival = Ftraceval*rhoF*Deltaval*Ractval/sigpi^2;
AssertZero["ngq_step02_trace_force_factorization", Simplify[(Fwval - fstarval*Gwval)^2 + (Fpival - Ftraceval*Gpival)^2]];
kestenLHS = (inextval + gammaval*rhoK*fcurval)^2;
kestenRHS = inextval^2 + 2*gammaval*inextval*rhoK*fcurval + gammaval^2*rhoK^2*fcurval^2;
AssertZero["ngq_step02_kesten_recursion_step", Expand[kestenLHS - kestenRHS]];
