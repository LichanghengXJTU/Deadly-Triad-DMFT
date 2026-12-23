Phi = {{p11, p12}, {p21, p22}};
wVec = {{w1}, {w2}};
VwLHS = Dot[Phi, wVec];
Kphi = Dot[Phi, Transpose[Phi]];
cwVec = Dot[Inverse[Transpose[Phi]], wVec];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
