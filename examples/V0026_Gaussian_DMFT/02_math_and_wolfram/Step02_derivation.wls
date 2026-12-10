DeclarePositive["Bbatch", "Ndim", "Mdim"];
lhsTD = wR*phis/Sqrt[Ndim] + gamma*wn*phisp/Sqrt[Ndim] - wn*phis/Sqrt[Ndim];
rhsTD = ((wR - wn)*phis + gamma*wn*phisp)/Sqrt[Ndim];
AssertZero["step02_td_residual_decomp", Simplify[lhsTD - rhsTD]];
lhsForce = kw*kc*rho*Delta*phis + cpi*feta*rho*Delta*R*psis/sigpi^2 + ceta*(inext + gamma*rho*feta - fetap)*psisp + cmu*Fmu;
rhsForce = Sqrt[Bbatch]*cw*kc*rho*Delta*phis + cpi*(1 + etan*psis/Sqrt[Mdim])*rho*Delta*R*psis/sigpi^2 + ceta*(inext*psisp + gamma*rho*feta*psisp - fetap*psisp) + cmu*Fmu;
AssertZero["step02_force_and_coupling_scaling", Simplify[(lhsForce - rhsForce) /. {kw -> Sqrt[Bbatch]*cw, feta -> 1 + etan*psis/Sqrt[Mdim]}]];
