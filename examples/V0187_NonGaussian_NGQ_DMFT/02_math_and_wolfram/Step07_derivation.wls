PhiMat = {{p11, p12}, {p21, p22}};
Ndim = 2;
wVec = {{w1}, {w2}};
Kphi = Dot[PhiMat, Transpose[PhiMat]]/Ndim;
cwVec = Sqrt[Ndim]*Dot[Inverse[Transpose[PhiMat]], wVec];
VwLHS = Dot[PhiMat, wVec]/Sqrt[Ndim];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
