DeclarePositive["Ndim", "Bbatch", "sigpi", "cw", "cpi", "ceta"];
tdLhs = (wR*phis)/Sqrt[Ndim] + gamma*(wn*phisp)/Sqrt[Ndim] - (wn*phis)/Sqrt[Ndim];
tdRhs = ((wR - wn)*phis + gamma*wn*phisp)/Sqrt[Ndim];
tdResid = Simplify[tdLhs - tdRhs];
AssertZero["step02_td_residual_decomp", tdResid];
forceDirect = cw*feta*rho*Deltaval*phis + cpi*feta*rho*Deltaval*Ract*psiS/sigpi^2 + ceta*(gamma*rho*feta - fetap)*psip;
forceBatch = (kw/Sqrt[Bbatch])*feta*rho*Deltaval*phis + (kpi/Sqrt[Bbatch])*feta*rho*Deltaval*Ract*psiS/sigpi^2 + (keta/Sqrt[Bbatch])*(gamma*rho*feta - fetap)*psip;
forceResid = Simplify[(forceDirect - forceBatch) /. {kw -> Sqrt[Bbatch]*cw, kpi -> Sqrt[Bbatch]*cpi, keta -> Sqrt[Bbatch]*ceta}];
AssertZero["step02_force_and_coupling_scaling", forceResid];
