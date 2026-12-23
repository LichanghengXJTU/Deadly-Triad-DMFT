DeclarePositive["Ndim"];
Phi = {{p11, p12}, {p21, p22}};
cwVec = {{c1}, {c2}};
wVec = Dot[Transpose[Phi], cwVec]/Sqrt[Ndim];
VwLHS = Dot[Phi, wVec]/Sqrt[Ndim];
Kphi = Dot[Phi, Transpose[Phi]]/Ndim;
VwRHS = Dot[Kphi, cwVec];
DiffVw = VwLHS - VwRHS;
AssertZero["ngq_step07_kernel_span_projection", Simplify[Tr[Dot[Transpose[DiffVw], DiffVw]]]];
