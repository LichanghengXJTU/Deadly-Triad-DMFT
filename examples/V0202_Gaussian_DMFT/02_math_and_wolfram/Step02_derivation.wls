DeclarePositive["Ndim", "Mdim", "Bbatch", "sigpi", "sigmu", "etaw", "etapi", "etaf"];
lhsTD = sampleReward + gamma*(wn*phisp)/Sqrt[Ndim] - (wn*phis)/Sqrt[Ndim];
rhsTD = (sampleReward + wn*(gamma*phisp-phis)/Sqrt[Ndim]);
AssertZero["step02_td_residual_decomp", Simplify[lhsTD - rhsTD]];
cw = etaw/(Bbatch*Sqrt[Ndim]);
kw = etaw/(Sqrt[Bbatch]*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
ceta = etaf/(Bbatch*Sqrt[Mdim]);
Fw = rho*DeltaTD;
Fpi = feta*rho*DeltaTD*Ract/sigpi^2;
Feta = isrc + gamma*rho*feta - fetaP;
lhsForce = (kw/Sqrt[Bbatch])*Fw*phiw + cpi*Fpi*psipi + ceta*Feta*psieta;
rhsForce = (etaw/(Bbatch*Sqrt[Ndim]))*(rho*DeltaTD)*phiw + (etapi/(Bbatch*Sqrt[Mdim]))*(feta*rho*DeltaTD*Ract/sigpi^2)*psipi + (etaf/(Bbatch*Sqrt[Mdim]))*(isrc + gamma*rho*feta - fetaP)*psieta;
resScale = kw - Sqrt[Bbatch]*cw;
AssertZero["step02_stochastic_force_scaling", Simplify[resScale + lhsForce - rhsForce]];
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
