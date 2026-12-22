Ndim = 2;
PhiMat = {{p11, p12}, {p21, p22}};
Kphi = Dot[PhiMat, Transpose[PhiMat]]/Ndim;
cwVec = {{cw1}, {cw2}};
wVec = Dot[Transpose[PhiMat], cwVec]/Sqrt[Ndim];
VwLHS = Dot[PhiMat, wVec]/Sqrt[Ndim];
AssertZero["ngq_step07_kernel_span_projection", Simplify[Expand[VwLHS - Dot[Kphi, cwVec]]]];
