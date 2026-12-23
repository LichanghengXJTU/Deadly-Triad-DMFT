phiMat = {{alpha, beta}, {gamma, delta}};
cwVec = {{c1}, {c2}};
Kphi = Dot[phiMat, Transpose[phiMat]];
VwLHS = Dot[phiMat, Dot[Transpose[phiMat], cwVec]];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
