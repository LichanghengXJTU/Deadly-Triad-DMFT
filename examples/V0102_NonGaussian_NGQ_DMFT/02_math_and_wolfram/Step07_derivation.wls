Phimat = {{p11, p12}, {p21, p22}};
cwVec = {{c1}, {c2}};
Kphi = Dot[Phimat, Transpose[Phimat]];
wVec = Dot[Transpose[Phimat], cwVec];
VwLHS = Dot[Phimat, wVec];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
