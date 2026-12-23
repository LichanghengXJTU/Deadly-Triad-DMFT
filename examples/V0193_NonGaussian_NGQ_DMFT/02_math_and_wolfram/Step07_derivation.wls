DeclarePositive["Ndim"];
Phi = {{phi11, phi12}, {phi21, phi22}};
Kphi = Dot[Phi, Transpose[Phi]]/Ndim;
cwVec = {{cw1}, {cw2}};
wvec = Dot[Transpose[Phi], cwVec]/Sqrt[Ndim];
VwLHS = Dot[Phi, wvec]/Sqrt[Ndim];
VwRHS = Dot[Kphi, cwVec];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - VwRHS]];
