PhiMat = {{p11, p12}, {p21, p22}};
wVec = {{w1}, {w2}};
Kphi = Dot[Transpose[PhiMat], PhiMat];
VwLHS = Dot[Transpose[PhiMat], wVec];
cwVec = Dot[Inverse[Kphi], Transpose[PhiMat], wVec];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
