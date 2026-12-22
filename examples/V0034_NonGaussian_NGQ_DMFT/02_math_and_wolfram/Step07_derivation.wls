Kphi = {{k11, k12}, {k21, k22}};
cvec = {{c1}, {c2}};
VwLHS = {{k11*c1 + k12*c2}, {k21*c1 + k22*c2}};
VwRHS = Dot[Kphi, cvec];
dvec = VwLHS - VwRHS;
AssertZero["ngq_step07_kernel_span_projection", Expand[Tr[Dot[Transpose[dvec], dvec]]]];
