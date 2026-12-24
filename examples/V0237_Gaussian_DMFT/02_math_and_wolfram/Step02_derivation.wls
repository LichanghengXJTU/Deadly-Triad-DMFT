DeclarePositive["sigpi", "sigmu", "Bbatch", "Ndim", "Mdim"]; tdResidual = sampleReward + gamma*wn*phisp/Sqrt[Ndim] - wn*phis/Sqrt[Ndim]; tdGrouped = sampleReward + wn*(gamma*phisp - phis)/Sqrt[Ndim]; AssertZero["step02_td_residual_decomp", Simplify[tdResidual - tdGrouped]]; cW = etaw/(Bbatch*Sqrt[Ndim]); kW = etaw/(Sqrt[Bbatch]*Sqrt[Ndim]); FwBatch = cW*Bbatch*feta*rho*DelBatch*phis; FwTarget = etaw*feta*rho*DelBatch*phis/Sqrt[Ndim]; cPi = etapi/(Bbatch*Sqrt[Mdim]); FpiBatch = cPi*Bbatch*fstar*rho*DelBatch*Ract*psis/sigpi^2; FpiTarget = etapi*fstar*rho*DelBatch*Ract*psis/Sqrt[Mdim]; cEta = etaf/(Bbatch*Sqrt[Mdim]); FetaScalar = iState + gamma*rho*feta - fetaNext; FetaBatch = cEta*Bbatch*FetaScalar*psiNext; FetaTarget = etaf*FetaScalar*psiNext/Sqrt[Mdim]; lhsCheck = Sqrt[Bbatch]*cW + FwBatch + FpiBatch*sigpi^2 + FetaBatch; rhsCheck = kW + FwTarget + FpiTarget + FetaTarget; AssertZero["step02_stochastic_force_scaling", Simplify[lhsCheck - rhsCheck]];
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
