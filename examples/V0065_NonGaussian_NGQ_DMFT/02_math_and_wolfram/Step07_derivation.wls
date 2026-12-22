DeclarePositive["k00", "k01", "k11", "cw0", "cw1"];
Kphi = {{k00, k01}, {k01, k11}};
cwVec = {{cw0}, {cw1}};
VwLHS = {{k00*cw0 + k01*cw1}, {k01*cw0 + k11*cw1}};
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
