DeclarePositive["gamma", "Ndim", "Mdim", "Bbatch", "sigpi"];
tdResidual = sampleReward + gamma*(wBefore*phiSucc)/Sqrt[Ndim] - (wBefore*phiS)/Sqrt[Ndim];
tdProjected = (sampleReward + wBefore*(gamma*phiSucc-phiS)/Sqrt[Ndim]);
AssertZero["step02_td_residual_decomp", Simplify[tdResidual - tdProjected]];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
ceta = etaf/(Bbatch*Sqrt[Mdim]);
kw = etaw/(Sqrt[Bbatch]*Sqrt[Ndim]);
fetaS = 1 + etaDotPsi/Sqrt[Mdim];
fetaSucc = 1 + etaDotPsiSucc/Sqrt[Mdim];
Fw = rhoVal*DeltaVal*phiS;
Fpi = rhoVal*DeltaVal*Ract*fetaS*psiS/sigpi^2;
Feta = (iSucc + gamma*rhoVal*fetaS - fetaSucc)*psiSucc;
batchLhs = cw*(Bbatch*Fw) + cpi*(Bbatch*Fpi) + ceta*(Bbatch*Feta);
batchRhs = kw*(Sqrt[Bbatch]*Fw) + (etapi/Sqrt[Mdim])*Fpi + (etaf/Sqrt[Mdim])*Feta;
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
