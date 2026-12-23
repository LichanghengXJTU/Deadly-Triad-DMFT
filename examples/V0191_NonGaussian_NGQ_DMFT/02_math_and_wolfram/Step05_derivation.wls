kc = etaw/Bbatch*Ftr*rho*Dlt;
ka = etapi/Bbatch*fstar*rho*Dlt*Ract/sigpi^2;
Qmat = {{kc*kc, kc*ka}, {ka*kc, ka*ka}};
Fmat = {{etaw^2/Bbatch^2*Ftr^2*rho^2*Dlt^2, etaw*etapi/Bbatch^2*Ftr*fstar*rho^2*Dlt^2*Ract/sigpi^2}, {etaw*etapi/Bbatch^2*Ftr*fstar*rho^2*Dlt^2*Ract/sigpi^2, etapi^2/Bbatch^2*fstar^2*rho^2*Dlt^2*Ract^2/sigpi^4}};
res = (Qmat[[1, 1]] - Fmat[[1, 1]]) + (Qmat[[1, 2]] - Fmat[[1, 2]]) + (Qmat[[2, 1]] - Fmat[[2, 1]]) + (Qmat[[2, 2]] - Fmat[[2, 2]]);
AssertZero["ngq_step05_trace_Q_order_params", Simplify[res]];
