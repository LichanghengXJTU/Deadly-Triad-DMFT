DeclarePositive["Ndim", "Mdim"];
DeclarePositive["Bbatch", "sigpi"];
AssertZero["step02_td_residual_decomp", Simplify[(sampleReward + gamma*wn*phisp/Sqrt[Ndim] - wn*phis/Sqrt[Ndim]) - (sampleReward + wn*(gamma*phisp - phis)/Sqrt[Ndim])]];
cw = etaw/(Bbatch*Sqrt[Ndim]);
kw = etaw/(Sqrt[Bbatch]*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
ceta = etaf/(Bbatch*Sqrt[Mdim]);
Fw = fetaS*rho*Delta*phis;
Fpi = k0*rho*Delta*R*psipi/sigpi^2;
Feta = (iStatePrime + gamma*rho*fetaS - fetaSPrime)*psip;
AssertZero["step02_stochastic_force_scaling", Simplify[(kw - Sqrt[Bbatch]*cw) + (cw*Bbatch*Fw - etaw*fetaS*rho*Delta*phis/Sqrt[Ndim]) + (cpi*Bbatch*Fpi - etapi*k0*rho*Delta*R*psipi/(Sqrt[Mdim]*sigpi^2)) + (ceta*Bbatch*Feta - etaf*(iStatePrime + gamma*rho*fetaS - fetaSPrime)*psip/Sqrt[Mdim])]];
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
