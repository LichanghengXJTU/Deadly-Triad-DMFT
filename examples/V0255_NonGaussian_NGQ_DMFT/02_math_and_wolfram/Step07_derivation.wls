Kphi = {{k11, k12}, {k12, k22}};
cwVec = {{cw1}, {cw2}};
VwLHS = {{k11*cw1 + k12*cw2}, {k12*cw1 + k22*cw2}};
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
