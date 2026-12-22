Phimat = {{p11, p12}, {p21, p22}};
cwVec = {{cw1}, {cw2}};
Kphi = Dot[Phimat, Transpose[Phimat]];
wvec = Dot[Transpose[Phimat], cwVec];
VwLHS = Dot[Phimat, wvec];
VwRHS = Dot[Kphi, cwVec];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - VwRHS]];
