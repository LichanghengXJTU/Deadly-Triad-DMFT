Phi = {{phi11, phi12}, {phi21, phi22}};
Kphi = Dot[Phi, Transpose[Phi]];
cwVec = {{cw1}, {cw2}};
wVec = Dot[Transpose[Phi], cwVec];
VwLHS = Dot[Phi, wVec];
AssertZero["ngq_step07_kernel_span_projection", Expand[VwLHS - Dot[Kphi, cwVec]]];
