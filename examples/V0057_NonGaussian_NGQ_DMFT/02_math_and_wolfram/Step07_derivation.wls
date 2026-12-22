DeclarePositive["f11", "f12", "f21", "f22", "w1", "w2"];
Fmat = {{f11, f12}, {f21, f22}};
Kphi = Dot[Fmat, Transpose[Fmat]];
wVec = {{w1}, {w2}};
cwVec = Dot[Inverse[Transpose[Fmat]], wVec];
VwLHS = Dot[Fmat, wVec];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
