cwVec = {{cw1}, {cw2}};
Fmat = {{f11, f12}, {f21, f22}};
Kphi = Dot[Fmat, Transpose[Fmat]];
VwLHS = Dot[Fmat, Dot[Transpose[Fmat], cwVec]];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
