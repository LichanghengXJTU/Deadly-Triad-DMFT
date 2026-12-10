Kphi = {{kph11, kph12}, {kph12, kph22}};
cwVec = {{cw1}, {cw2}};
Kc = (1/2)*Dot[Transpose[cwVec], Kphi, cwVec][[1, 1]];
VwLHS = {{D[Kc, cw1]}, {D[Kc, cw2]}};
AssertZero["ngq_step07_kernel_span_projection", FullSimplify[VwLHS - Dot[Kphi, cwVec]]];
