DeclarePositive["Ndim"];
Phi = {{phi11, phi12}, {phi21, phi22}};
Kphi = (1/Ndim)*Dot[Phi, Transpose[Phi]];
cwVec = {{cw1}, {cw2}};
wParam = (1/Sqrt[Ndim])*Dot[Transpose[Phi], cwVec];
VwLHS = (1/Sqrt[Ndim])*Dot[Phi, wParam];
VwRHS = Dot[Kphi, cwVec];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - VwRHS]];
