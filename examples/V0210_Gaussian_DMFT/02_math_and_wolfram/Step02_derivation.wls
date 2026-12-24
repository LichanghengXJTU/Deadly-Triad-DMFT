DeclarePositive["Bbatch", "Ndim", "Mdim", "sigpi"];
tdLhs = sampleReward + gamma*(wn*phisp)/Sqrt[Ndim] - (wn*phis)/Sqrt[Ndim];
tdRhs = (sampleReward + wn*(gamma*phisp-phis)/Sqrt[Ndim]);
AssertZero["step02_td_residual_decomp", Simplify[tdLhs - tdRhs]];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
ceta = etaf/(Bbatch*Sqrt[Mdim]);
kw = Sqrt[Bbatch]*cw;
kpi = Sqrt[Bbatch]*cpi;
keta = Sqrt[Bbatch]*ceta;
Fw = fstar*rho*Delta;
Fpi = fetaS*rho*Delta*R/(sigpi^2);
Feta = iNext + gamma*rho*fetaS - fetaSp;
batchLhs = cw*Bbatch*Fw*phis + cpi*Bbatch*Fpi*psis + ceta*Bbatch*Feta*psisp;
batchRhs = kw*Sqrt[Bbatch]*fstar*rho*Delta*phis + kpi*Sqrt[Bbatch]*(1/sigpi^2)*fetaS*rho*Delta*R*psis + keta*Sqrt[Bbatch]*(iNext + gamma*rho*fetaS - fetaSp)*psisp;
AssertZero["step02_stochastic_force_scaling", Simplify[batchLhs - batchRhs]];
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
