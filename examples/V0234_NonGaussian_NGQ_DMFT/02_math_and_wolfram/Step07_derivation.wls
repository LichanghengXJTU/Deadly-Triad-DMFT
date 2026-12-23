PhiMat = {{p11, p12}, {p21, p22}};
Ndim = 2;
Kphi = Dot[PhiMat, Transpose[PhiMat]]/Ndim;
wVec = {{w1}, {w2}};
VwLHS = Dot[PhiMat, wVec]/Sqrt[Ndim];
cwVec = Sqrt[Ndim]*Dot[Transpose[Inverse[PhiMat]], wVec];
AssertZero["ngq_step07_kernel_span_projection", FullSimplify[VwLHS - Dot[Kphi, cwVec]]];
