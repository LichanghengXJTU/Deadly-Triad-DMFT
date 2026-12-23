Kphi = {{k11, k12}, {k21, k22}};
cwVec = {{c1}, {c2}};
VwLHS = {{k11*c1 + k12*c2}, {k21*c1 + k22*c2}};
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
