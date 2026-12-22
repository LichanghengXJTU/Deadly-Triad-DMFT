Gw = rho*Delta;
Gpi = rho*Delta*Ract/sigpi^2;
forceRaw = etaW*Fcur*rho*Delta*phi/(Bbatch*Sqrt[Ndim]) + etaPi*rho*Delta*Ract*psi/(Bbatch*Sqrt[Mdim]*sigpi^2);
forceFac = etaW*Fcur*Gw*phi/(Bbatch*Sqrt[Ndim]) + etaPi*(1*Gpi)*psi/(Bbatch*Sqrt[Mdim]);
AssertZero["ngq_step02_trace_force_factorization", Simplify[forceRaw - forceFac]];
iNext = inext;
kestenL = (iNext + gamma*rho*Fcur)^2;
kestenR = iNext^2 + 2*gamma*iNext*rho*Fcur + gamma^2*rho^2*Fcur^2;
AssertZero["ngq_step02_kesten_recursion_step", Expand[kestenL - kestenR]];
