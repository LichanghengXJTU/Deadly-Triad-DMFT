PhiMat = {{p11, p12}, {p21, p22}};
cwVec = {{c1}, {c2}};
wVec = Dot[Transpose[PhiMat], cwVec];
VwLHS = Dot[PhiMat, wVec];
Kphi = Dot[PhiMat, Transpose[PhiMat]];
VwRHS = Dot[Kphi, cwVec];
AssertZero["ngq_step07_kernel_span_projection", Simplify[Expand[VwLHS - VwRHS]]];
