PhiMat = {{p11, p12}, {p21, p22}};
cwVec = {{c1}, {c2}};
Ndim = nscale;
Kphi = Dot[PhiMat, Transpose[PhiMat]]/Ndim;
wVec = Dot[Transpose[PhiMat], cwVec]/Sqrt[Ndim];
VwLHS = Dot[PhiMat, wVec]/Sqrt[Ndim];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
