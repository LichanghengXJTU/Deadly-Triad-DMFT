DeclarePositive["Ndim"];
Phi = {{phi11, phi12}, {phi21, phi22}};
cwVec = {{cw1}, {cw2}};
wVec = Dot[Transpose[Phi], cwVec]/Sqrt[Ndim];
VwLHS = Dot[Phi, wVec]/Sqrt[Ndim];
Kphi = Dot[Phi, Transpose[Phi]]/Ndim;
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
