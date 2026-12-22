Ndim = 2;
PhiMat = {{p11, p12}, {p21, p22}};
wVec = {{w1}, {w2}};
VwLHS = Dot[PhiMat, wVec]/Sqrt[Ndim];
Kphi = Dot[PhiMat, Transpose[PhiMat]]/Ndim;
cwVec = Sqrt[Ndim]*Dot[Inverse[Transpose[PhiMat]], wVec];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
