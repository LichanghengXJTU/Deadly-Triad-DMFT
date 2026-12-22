DeclarePositive["Ndim"];
phi1 = {{p11}, {p12}};
phi2 = {{p21}, {p22}};
cwVec = {{cw1}, {cw2}};
wvec = (cw1*phi1 + cw2*phi2)/Sqrt[Ndim];
Kphi = {{(Dot[Transpose[phi1], phi1])[[1, 1]]/Ndim, (Dot[Transpose[phi1], phi2])[[1, 1]]/Ndim}, {(Dot[Transpose[phi2], phi1])[[1, 1]]/Ndim, (Dot[Transpose[phi2], phi2])[[1, 1]]/Ndim}};
VwLHS = {{(Dot[Transpose[phi1], wvec])[[1, 1]]/Sqrt[Ndim]}, {(Dot[Transpose[phi2], wvec])[[1, 1]]/Sqrt[Ndim]}};
AssertZero["ngq_step07_kernel_span_projection", Simplify[Expand[VwLHS - Dot[Kphi, cwVec]]]];
