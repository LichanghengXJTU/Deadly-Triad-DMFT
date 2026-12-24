cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
kw = Sqrt[Bbatch]*cw;
tdLHS = sampleReward + gamma*wn*phisp/Sqrt[Ndim] - wn*phis/Sqrt[Ndim];
tdRHS = (sampleReward + wn*(gamma*phisp-phis)/Sqrt[Ndim]);
AssertZero["step02_td_residual_decomp", Simplify[tdLHS - tdRHS]];
ka = 1;
kzero = 1 + xstate/2;
Fw = kzero*rho*Deltab*phiw;
Fpi = ka*rho*Deltab*Ract*psiw/sigpi^2;
Fmu = 0;
forceLHS = kw*Fw/Sqrt[Bbatch] + cpi*Fpi + Fmu;
forceRHS = etaw*kzero*rho*Deltab*phiw/(Bbatch*Sqrt[Ndim]) + etapi*rho*Deltab*Ract*psiw/(Bbatch*Sqrt[Mdim]*sigpi^2);
AssertZero["step02_stochastic_force_scaling", Simplify[forceLHS - forceRHS]];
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
