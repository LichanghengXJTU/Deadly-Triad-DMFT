DeclarePositive["Bbatch", "Ndim", "Mdim", "sigpi", "etaw", "etapi", "k0"];
DeltaOne = sampleReward + gamma*wn*phisp/Sqrt[Ndim] - wn*phis/Sqrt[Ndim];
DeltaTwo = sampleReward + wn*(gamma*phisp - phis)/Sqrt[Ndim];
AssertZero["step02_td_residual_decomp", Simplify[DeltaOne - DeltaTwo]];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
kw = etaw/(Sqrt[Bbatch]*Sqrt[Ndim]);
kpi = etapi/(Sqrt[Bbatch]*Sqrt[Mdim]);
kcVal = 1;
kaVal = k0;
Fw = kcVal*rho*DeltaField*phis;
Fpi = kaVal*rho*DeltaField*Ract*psiS/sigpi^2;
FsumW = batchSumW;
AssertZero["step02_stochastic_force_scaling", Simplify[(Fw - rho*DeltaField*phis) + (sigpi^2*Fpi - k0*rho*DeltaField*Ract*psiS) + (Sqrt[Bbatch]*cw - kw) + (Sqrt[Bbatch]*cpi - kpi) + (cw*FsumW - kw*FsumW/Sqrt[Bbatch])]];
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
