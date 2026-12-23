Phimat = {{a, b}, {c, d}};
yVec = {{u1}, {u2}};
Kphi = Dot[Phimat, Transpose[Phimat]];
VwLHS = Dot[Phimat, yVec];
cwVec = Dot[Inverse[Kphi], Dot[Phimat, yVec]];
AssertZero["ngq_step07_kernel_span_projection", FullSimplify[VwLHS - Dot[Kphi, cwVec]]];
