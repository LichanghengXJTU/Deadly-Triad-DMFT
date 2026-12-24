DeclarePositive["Ndim", "Mdim", "Bbatch", "sigpi", "gamma"];
wTerm = sampleReward + gamma*wn*phisp/Sqrt[Ndim] - wn*phis/Sqrt[Ndim];
wTermGrouped = (sampleReward + wn*(gamma*phisp-phis)/Sqrt[Ndim]);
AssertZero["step02_td_residual_decomp", Simplify[wTerm - wTermGrouped]];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
kw = etaw/(Sqrt[Bbatch]*Sqrt[Ndim]);
Fw = kc*rho*Delta*phis;
Fpi = ka*rho*Delta*R*psis/sigpi^2;
batchUpdate = cw*Fw + cpi*Fpi;
expandedUpdate = etaw*kc*rho*Delta*phis/(Bbatch*Sqrt[Ndim]) + etapi*ka*rho*Delta*R*psis/(Bbatch*Sqrt[Mdim]*sigpi^2);
lhsForce = Sqrt[Bbatch]*batchUpdate + kw;
rhsForce = Sqrt[Bbatch]*expandedUpdate + Sqrt[Bbatch]*cw;
AssertZero["step02_stochastic_force_scaling", Simplify[lhsForce - rhsForce]];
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
