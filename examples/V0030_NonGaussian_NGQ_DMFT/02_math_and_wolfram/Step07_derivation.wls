Umat = {{a1, b1}, {a2, b2}};
cwVec = {{c1}, {c2}};
Kphi = Dot[Umat, Transpose[Umat]];
coeffVec = Dot[Transpose[Umat], cwVec];
VwLHS = Dot[Umat, coeffVec];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
