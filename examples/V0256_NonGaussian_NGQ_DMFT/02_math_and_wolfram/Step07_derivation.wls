DeclarePositive["Ndim"];
Phi = {{phi11, phi12}, {phi21, phi22}};
cwVec = {{c1}, {c2}};
wVec = (1/Sqrt[Ndim]) * Dot[Transpose[Phi], cwVec];
VwLHS = (1/Sqrt[Ndim]) * Dot[Phi, wVec];
Kphi = (1/Ndim) * Dot[Phi, Transpose[Phi]];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
