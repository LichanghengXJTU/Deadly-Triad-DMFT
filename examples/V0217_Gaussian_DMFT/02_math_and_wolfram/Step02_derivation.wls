DeclarePositive["sigpi", "sigmu", "etaw", "etapi", "Bbatch", "Ndim", "Mdim"];
tdRaw = sampleReward + gamma*wn*phisp/Sqrt[Ndim] - wn*phis/Sqrt[Ndim];
tdGrouped = (sampleReward + wn*(gamma*phisp-phis)/Sqrt[Ndim]);
AssertZero["step02_td_residual_decomp", Simplify[tdRaw - tdGrouped]];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
kw = Sqrt[Bbatch]*cw;
rho = (sigmu/sigpi)*Exp[-R^2/(2*sigpi^2) + (R - tau)^2/(2*sigmu^2)];
Fw = rho*Delta*phis;
Fpi = fstar*rho*Delta*(R/sigpi^2)*psis;
FwBatchAlt = etaw*rho*Delta*phis/(Bbatch*Sqrt[Ndim]);
FpiBatch = cpi*Fpi;
FpiBatchAlt = etapi*fstar*Delta*R*psis*(sigmu/sigpi^3)*Exp[-R^2/(2*sigpi^2) + (R - tau)^2/(2*sigmu^2)]/(Bbatch*Sqrt[Mdim]);
kwAlt = etaw/(Sqrt[Bbatch]*Sqrt[Ndim]);
forceResidual = cw*Fw - FwBatchAlt + FpiBatch - FpiBatchAlt + kw - kwAlt;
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
