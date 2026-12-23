PhiMat = {{p11, p12}, {p21, p22}};
cwVec = {{cw1}, {cw2}};
Kphi = Dot[PhiMat, Transpose[PhiMat]];
VwLHS = Dot[PhiMat, Dot[Transpose[PhiMat], cwVec]];
VwRHS = Dot[Kphi, cwVec];
VwDiff = VwLHS - VwRHS;
VwDiffScalar = Expand[VwDiff[[1, 1]]] + Expand[VwDiff[[2, 1]]];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwDiffScalar]];
