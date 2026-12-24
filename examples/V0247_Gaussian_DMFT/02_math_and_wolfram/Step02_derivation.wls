sampleReward = rSample; tdRaw = sampleReward + gamma*wn*phisp/Sqrt[Ndim] - wn*phis/Sqrt[Ndim]; tdGrouped = sampleReward + wn*(gamma*phisp - phis)/Sqrt[Ndim]; AssertZero["step02_td_residual_decomp", Simplify[tdRaw - tdGrouped]]; cw = etaw/(Bbatch*Sqrt[Ndim]); kw = Sqrt[Bbatch]*cw; kwAlt = etaw/(Sqrt[Bbatch]*Sqrt[Ndim]); cpi = etapi/(Bbatch*Sqrt[Mdim]); kpi = Sqrt[Bbatch]*cpi; kpiAlt = etapi/(Sqrt[Bbatch]*Sqrt[Mdim]); deltaField = sampleReward + wn*(gamma*phisp - phis)/Sqrt[Ndim]; Ract = aDraw - mpiMean; fstar = dOcc/qOcc; rhoval = (sigmu/sigpi)*Exp[-Ract^2/(2*sigpi^2) + (Ract - tauField)^2/(2*sigmu^2)]; k0s = 1 + xs/2; FwCombined = k0s*rhoval*deltaField*phis; FwFactored = (1 + xs/2)*rhoval*deltaField*phis; actorScore = (aDraw - mpiMean)/sigpi^2; FpiCombined = (dOcc/qOcc)*rhoval*deltaField*Ract*psis/sigpi^2; FpiFactored = fstar*rhoval*deltaField*actorScore*psis; scalingLhs = kw + kpi + FwCombined + FpiCombined; scalingRhs = kwAlt + kpiAlt + FwFactored + FpiFactored; AssertZero["step02_stochastic_force_scaling", Simplify[scalingLhs - scalingRhs]];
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
