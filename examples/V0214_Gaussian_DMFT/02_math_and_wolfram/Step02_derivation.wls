DeclarePositive["Bbatch", "Ndim"];
DeclarePositive["Mdim", "sigpi"];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etap/(Bbatch*Sqrt[Mdim]);
ceta = etaf/(Bbatch*Sqrt[Mdim]);
kw = Sqrt[Bbatch]*cw;
tdLHS = sampleReward + gamma*wn*phisp/Sqrt[Ndim] - wn*phis/Sqrt[Ndim];
tdRHS = sampleReward + wn*(gamma*phisp - phis)/Sqrt[Ndim];
AssertZero["step02_td_residual_decomp", Simplify[tdLHS - tdRHS]];
sumFw = Fw1 + Fw2;
scalingW = cw*sumFw - kw*(sumFw/Sqrt[Bbatch]);
scalingPi = cpi*(1 + etaPsiS/Sqrt[Mdim])*rho*Delta*R*psiAct/sigpi^2 - cpi*(1 + etaPsiS/Sqrt[Mdim])*rho*Delta*(R/sigpi^2)*psiAct;
scalingEta = ceta*(iNext + gamma*rho*(1 + etaPsiS/Sqrt[Mdim]) - (1 + etaPsiSp/Sqrt[Mdim]))*psiSp - ceta*(iNext*psiSp + (gamma*rho*(1 + etaPsiS/Sqrt[Mdim]) - (1 + etaPsiSp/Sqrt[Mdim]))*psiSp);
forceAndCouplingResidual = scalingW + scalingPi + scalingEta;
AssertZero["step02_stochastic_force_scaling", Simplify[forceAndCouplingResidual]];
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
