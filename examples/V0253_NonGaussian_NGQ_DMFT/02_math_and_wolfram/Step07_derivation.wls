Phi = {{a, b}, {c, d}};
cwVec = {{u}, {v}};
Kphi = Dot[Phi, Transpose[Phi]];
wVec = Dot[Transpose[Phi], cwVec];
VwLHS = Dot[Phi, wVec];
VwRHS = Dot[Kphi, cwVec];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - VwRHS]];
