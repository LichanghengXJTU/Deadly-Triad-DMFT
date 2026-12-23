PhiMat = {{p11, p12}, {p21, p22}};
cwVec = {{cw1}, {cw2}};
Kphi = {{p11^2 + p12^2, p11*p21 + p12*p22}, {p21*p11 + p22*p12, p21^2 + p22^2}};
VwLHS = Dot[PhiMat, Dot[Transpose[PhiMat], cwVec]];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
