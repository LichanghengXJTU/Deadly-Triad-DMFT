DeclarePositive["a", "d"];
Kphi = {{a, b}, {c, d}};
cwVec = {{u}, {v}};
VwLHS = {{a*u + b*v}, {c*u + d*v}};
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
