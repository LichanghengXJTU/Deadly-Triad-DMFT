Fmat = {{p11, p12}, {p21, p22}};
Kphi = Dot[Fmat, Transpose[Fmat]];
cwVec = {{c1}, {c2}};
primalVec = Dot[Transpose[Fmat], cwVec];
VwLHS = Dot[Fmat, primalVec];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
