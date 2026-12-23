phiMat = {{2, 1}, {0, 1}};
wCritVec = {{wCrit1}, {wCrit2}};
VwLHS = Dot[phiMat, wCritVec];
Kphi = Dot[phiMat, Transpose[phiMat]];
cwVec = Dot[Inverse[Kphi], VwLHS];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
