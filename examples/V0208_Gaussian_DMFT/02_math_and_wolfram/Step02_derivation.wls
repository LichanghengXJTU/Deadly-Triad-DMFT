deltaTDraw = sampleReward + gamma*wn*phisp/Sqrt[Ndim] - wn*phis/Sqrt[Ndim];
deltaTDcompact = sampleReward + wn*(gamma*phisp - phis)/Sqrt[Ndim];
AssertZero["step02_td_residual_decomp", Simplify[deltaTDraw - deltaTDcompact]];
cw = etaw/(Bbatch*Sqrt[Ndim]);
kw = Sqrt[Bbatch]*cw;
cpi = etapi/(Bbatch*Sqrt[Mdim]);
Fw = fc*rho*Delta*phiComp;
Fpi = ka*rho*Delta*(aact - mpi)*psiComp/sigpi^2;
forceBatch = kw*Fw/Sqrt[Bbatch] + cpi*Fpi;
forceBatchCombined = (etaw*fc*rho*Delta*phiComp*Sqrt[Mdim]*sigpi^2 + etapi*ka*rho*Delta*(aact - mpi)*psiComp*Sqrt[Ndim])/(Bbatch*Sqrt[Ndim]*Sqrt[Mdim]*sigpi^2);
AssertZero["step02_stochastic_force_scaling", Simplify[forceBatch - forceBatchCombined]];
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
