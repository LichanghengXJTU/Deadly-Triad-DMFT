phi1 = {{a1}, {b1}};
phi2 = {{a2}, {b2}};
Kphi = Dot[phi1, Transpose[phi1]] + Dot[phi2, Transpose[phi2]];
cwVec = {{c1}, {c2}};
VwLHS = Dot[phi1, Dot[Transpose[phi1], cwVec]] + Dot[phi2, Dot[Transpose[phi2], cwVec]];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
