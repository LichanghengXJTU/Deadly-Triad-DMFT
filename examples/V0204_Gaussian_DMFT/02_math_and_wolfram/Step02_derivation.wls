DeclarePositive["Ndim", "Bbatch"];
DeclarePositive["Mdim", "sigpi"];
lhsTd = sampleReward + gamma*(wn*phisp)/Sqrt[Ndim] - (wn*phis)/Sqrt[Ndim];
rhsTd = (sampleReward + wn*(gamma*phisp-phis)/Sqrt[Ndim]);
AssertZero["step02_td_residual_decomp", Simplify[lhsTd - rhsTd]];
cw = etaw/(Bbatch*Sqrt[Ndim]);
kw = etaw/(Sqrt[Bbatch]*Sqrt[Ndim]);
cpi = etap/(Bbatch*Sqrt[Mdim]);
Fw = kc*rho*Delta*phis;
Fpi = ka*rho*Delta*Ract*psis/sigpi^2;
kwResidual = kw - Sqrt[Bbatch]*cw;
criticResidual = cw*Fw - etaw*kc*rho*Delta*phis/(Bbatch*Sqrt[Ndim]);
actorResidual = cpi*Fpi - etap*ka*rho*Delta*Ract*psis/(Bbatch*Sqrt[Mdim]*sigpi^2);
forceResidual = kwResidual + criticResidual + actorResidual;
AssertZero["step02_stochastic_force_scaling", Simplify[forceResidual]];
etapi = etap;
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
