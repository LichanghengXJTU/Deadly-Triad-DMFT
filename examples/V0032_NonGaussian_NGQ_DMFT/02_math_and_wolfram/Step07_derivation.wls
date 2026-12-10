Kphi = {{k11, k12}, {k21, k22}};
cwVec = {{c1}, {c2}};
Col1 = {{k11}, {k21}};
Col2 = {{k12}, {k22}};
VwLHS = cwVec[[1, 1]]*Col1 + cwVec[[2, 1]]*Col2;
VwRHS = Dot[Kphi, cwVec];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - VwRHS]];
