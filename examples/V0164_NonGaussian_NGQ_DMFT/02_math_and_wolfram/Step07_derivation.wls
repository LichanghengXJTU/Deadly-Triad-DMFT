Ndim = nd;
Phi = {{p11, p12}, {p21, p22}};
Kphi = Dot[Phi, Transpose[Phi]]/Ndim;
cwVec = {{cw1}, {cw2}};
wcrit = Dot[Transpose[Phi], cwVec]/Sqrt[Ndim];
VwLHS = Dot[Phi, wcrit]/Sqrt[Ndim];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
