Phi = {{1/2, 1/3}, {2/5, 3/7}};
wVec = {{5/11}, {7/13}};
Kphi = Dot[Transpose[Phi], Phi];
VwLHS = Dot[Transpose[Phi], wVec];
cwVec = Dot[Inverse[Kphi], VwLHS];
VwRHS = Dot[Kphi, cwVec];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - VwRHS]];
