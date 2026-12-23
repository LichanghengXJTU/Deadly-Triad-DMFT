Phi = {{p11, p12}, {p21, p22}};
cwVec = {{cw1}, {cw2}};
wVec = Dot[Transpose[Phi], cwVec];
VwLHS = Dot[Phi, wVec];
Kphi = Dot[Phi, Transpose[Phi]];
VwRHS = Dot[Kphi, cwVec];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - VwRHS]];
