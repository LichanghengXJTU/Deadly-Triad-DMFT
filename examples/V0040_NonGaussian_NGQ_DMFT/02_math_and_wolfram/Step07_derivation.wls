Kphi = {{k11, k12}, {k21, k22}};
cwVec = {{cw11, cw12}, {cw21, cw22}};
VwLHS = {{k11*cw11 + k12*cw21, k11*cw12 + k12*cw22}, {k21*cw11 + k22*cw21, k21*cw12 + k22*cw22}};
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
