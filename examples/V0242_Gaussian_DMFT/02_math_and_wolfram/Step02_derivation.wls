DeclarePositive["sigpi", "sigmu"];
DeclarePositive["Bbatch", "Ndim"];
sampleReward = rSample;
deltaL = sampleReward + gamma*wn*phisp/Sqrt[Ndim] - wn*phis/Sqrt[Ndim];
deltaR = sampleReward + wn*(gamma*phisp - phis)/Sqrt[Ndim];
AssertZero["step02_td_residual_decomp", Simplify[deltaL - deltaR]];
cw = etaw/(Bbatch*Sqrt[Ndim]);
kw = Sqrt[Bbatch]*cw;
kwAlt = etaw/(Sqrt[Bbatch]*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
psiVec = {{psi1}, {psi2}};
FpiVec = fstar*rho*Delt*Ract*(1/sigpi^2)*psiVec;
targetInc = cpi*FpiVec[[1, 1]];
targetAlt = etapi*fstar*rho*Delt*Ract*psi1/(Bbatch*Sqrt[Mdim]*sigpi^2);
AssertZero["step02_stochastic_force_scaling", FullSimplify[(kw - kwAlt) + (targetInc - targetAlt)]];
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
