phiVec = {{p1}, {p2}};
cwVec = {{c1}, {c2}};
Kphi = Dot[phiVec, Transpose[phiVec]];
VwLHS = {{p1*(p1*c1 + p2*c2)}, {p2*(p1*c1 + p2*c2)}};
VwDiff = VwLHS - Dot[Kphi, cwVec];
AssertZero["ngq_step07_kernel_span_projection", Simplify[Tr[Dot[Transpose[VwDiff], VwDiff]]]];
