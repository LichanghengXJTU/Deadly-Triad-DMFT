Phi = {{p11, p12}, {p21, p22}};
Kphi = Dot[Transpose[Phi], Phi];
cwVec = {{c1}, {c2}};
wVec = Dot[Phi, cwVec];
VwLHS = Dot[Transpose[Phi], wVec];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
