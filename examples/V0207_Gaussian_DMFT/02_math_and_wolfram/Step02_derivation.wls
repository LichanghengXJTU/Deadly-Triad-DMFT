DeclarePositive["Bbatch", "Ndim", "Mdim", "sigpi", "sigmu", "gamma"];
lhsTD = sampleReward + gamma*(wn*phisp)/Sqrt[Ndim] - (wn*phis)/Sqrt[Ndim];
rhsTD = (sampleReward + wn*(gamma*phisp-phis)/Sqrt[Ndim]);
AssertZero["step02_td_residual_decomp", Expand[lhsTD - rhsTD]];
cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etap/(Bbatch*Sqrt[Mdim]);
kw = Sqrt[Bbatch]*cw;
kc = fstar;
ka = 1;
Fw = kc*rho*Delta*phi;
Fpi = ka*rho*Delta*R*psi/sigpi^2;
lhsForce = etaw*fstar*rho*Delta*phi/(Bbatch*Sqrt[Ndim]) + etap*rho*Delta*R*psi/(Bbatch*Sqrt[Mdim]*sigpi^2) + kw;
rhsForce = cw*Fw + cpi*Fpi + etaw/(Sqrt[Bbatch]*Sqrt[Ndim]);
AssertZero["step02_stochastic_force_scaling", Simplify[lhsForce - rhsForce]];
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
