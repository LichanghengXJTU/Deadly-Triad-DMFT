DeclarePositive["p11", "p12", "p21", "p22", "cw1", "cw2"];
PhiMat = {{p11, p12}, {p21, p22}};
cwVec = {{cw1}, {cw2}};
Kphi = Dot[Transpose[PhiMat], PhiMat];
VwLHS = Dot[Transpose[PhiMat], Dot[PhiMat, cwVec]];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
