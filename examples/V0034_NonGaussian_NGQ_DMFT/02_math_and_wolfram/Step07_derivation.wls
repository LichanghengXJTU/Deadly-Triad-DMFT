Kphi = {{k11, k12}, {k21, k22}};
cwVec = {{cw1}, {cw2}};
VwLHS = {{k11*cw1 + k12*cw2}, {k21*cw1 + k22*cw2}};
VwRes = VwLHS - Dot[Kphi, cwVec];
VwNorm = Tr[Dot[Transpose[VwRes], VwRes]];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwNorm]];
