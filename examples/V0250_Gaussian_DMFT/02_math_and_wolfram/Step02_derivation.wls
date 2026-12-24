DeclarePositive["sigpi", "sigmu", "Ndim", "Mdim", "Bbatch", "etaw", "etapi"];
tdLHS = sampleReward + gamma*(wn*phisp)/Sqrt[Ndim] - (wn*phis)/Sqrt[Ndim];
tdRHS = (sampleReward + wn*(gamma*phisp-phis)/Sqrt[Ndim]);
AssertZero["step02_td_residual_decomp", Simplify[tdLHS - tdRHS]];
forceLHS = cw*Fw + cpi*Fpi + kw;
forceRHS = etaw*fnstar*rho*Delta*phi/(Bbatch*Sqrt[Ndim]) + etapi*rho*Delta*R*psi/(Bbatch*Sqrt[Mdim]*sigpi^2) + Sqrt[Bbatch]*cw;
forceDiff = forceLHS - forceRHS;
forceResidual = forceDiff /. {cw -> etaw/(Bbatch*Sqrt[Ndim]), Fw -> fnstar*rho*Delta*phi, cpi -> etapi/(Bbatch*Sqrt[Mdim]), Fpi -> rho*Delta*R*psi/sigpi^2, kw -> etaw/(Sqrt[Bbatch]*Sqrt[Ndim])};
AssertZero["step02_stochastic_force_scaling", Simplify[forceResidual]];
(* sumFpi is the sum of Bbatch unscaled actor-force coordinates.
   Each row uses the same old policy pair. The offsets have no force. *)
piBatch = oldPi + etapi*(sumFpi/Sqrt[Mdim] + Bbatch*lambdaD*(oldMu-oldPi))/Bbatch;
muBatch = oldMu + etamu*(oldPi-oldMu);
bpBatch = oldBiasPi + etapi*(Bbatch*lambdaD*(oldBiasMu-oldBiasPi))/Bbatch;
bmBatch = oldBiasMu + etamu*(oldBiasPi-oldBiasMu);
piMap = (1-etapi*lambdaD)*oldPi + etapi*lambdaD*oldMu + etapi*sumFpi/(Bbatch*Sqrt[Mdim]);
muMapD = etamu*oldPi + (1-etamu)*oldMu;
bpMap = (1-etapi*lambdaD)*oldBiasPi + etapi*lambdaD*oldBiasMu;
bmMap = etamu*oldBiasPi + (1-etamu)*oldBiasMu;
batchRows = {{piBatch,bpBatch},{muBatch,bmBatch}};
mappedRows = {{piMap,bpMap},{muMapD,bmMap}};
AssertZero["step02_force_and_coupling_scaling", Simplify[batchRows - mappedRows]];
