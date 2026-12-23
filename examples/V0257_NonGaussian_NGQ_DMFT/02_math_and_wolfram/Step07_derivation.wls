Phi = {{p11, p12}, {p21, p22}};
cwVec = {{cw1}, {cw2}};
wCrit = (1/Sqrt[Ndim])*Dot[Phi, cwVec];
VwLHS = (1/Sqrt[Ndim])*Dot[Transpose[Phi], wCrit];
Kphi = (1/Ndim)*Dot[Transpose[Phi], Phi];
VwRHS = Dot[Kphi, cwVec];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - VwRHS]];
