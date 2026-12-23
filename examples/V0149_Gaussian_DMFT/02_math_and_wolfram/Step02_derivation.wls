DeclarePositive["sigpi", "sigmu", "etaW", "etaPi", "Ndim", "Mdim", "Bbatch", "gam", "rho", "phis", "phisp", "psistar", "Deltaval", "Rval"];
lhsTD = wR*phis/Sqrt[Ndim] + gam*wn*phisp/Sqrt[Ndim] - wn*phis/Sqrt[Ndim];
rhsTD = ((wR - wn)*phis + gam*wn*phisp)/Sqrt[Ndim];
AssertZero["step02_td_residual_decomp", Simplify[lhsTD - rhsTD]];
forceBalance = kw*Fw/Sqrt[Bbatch] + cpi*Fpi - cw*Fw - etaPi*rho*Deltaval*Rval*psistar/(Bbatch*Sqrt[Mdim]*sigpi^2);
forceSub1 = forceBalance /. {kw -> Sqrt[Bbatch]*cw, cpi -> etaPi/(Bbatch*Sqrt[Mdim]), Fw -> rho*Deltaval*phis, Fpi -> rho*Deltaval*Rval*psistar/sigpi^2};
forceSub2 = forceSub1 /. {cw -> etaW/(Bbatch*Sqrt[Ndim])};
AssertZero["step02_force_and_coupling_scaling", Simplify[forceSub2]];
