DeclarePositive["Ndim"];
Phimat = {{p11, p12}, {p21, p22}};
cwVec = {{cw1}, {cw2}};
wvec = (1/Sqrt[Ndim])*Dot[Transpose[Phimat], cwVec];
VwLHS = (1/Sqrt[Ndim])*Dot[Phimat, wvec];
Kphi = (1/Ndim)*Dot[Phimat, Transpose[Phimat]];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
