Phi = {{p11, p12}, {p21, p22}};
Kphi = Dot[Phi, Transpose[Phi]];
cwVec = {{cw1}, {cw2}};
wVec = Dot[Transpose[Phi], cwVec];
VwLHS = Dot[Phi, wVec];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
