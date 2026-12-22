PhiMat = {{p11, p12}, {p21, p22}};
wVec = {{w1}, {w2}};
VwLHS = Dot[PhiMat, wVec];
Kphi = Dot[PhiMat, Transpose[PhiMat]];
cwVec = Dot[Inverse[Transpose[PhiMat]], wVec];
ProjectedVw = Dot[Kphi, cwVec];
Diff = VwLHS - ProjectedVw;
AssertZero["ngq_step07_kernel_span_projection", FullSimplify[Diff]];
