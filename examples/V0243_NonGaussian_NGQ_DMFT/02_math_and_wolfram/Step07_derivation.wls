Kphi = {{k11, k12}, {k21, k22}};
cwVec = {{cw1}, {cw2}};
KphiT = Transpose[Kphi];
Gram = Dot[KphiT, Kphi];
Vraw = Dot[Kphi, cwVec];
VwLHS = Dot[Kphi, Dot[Inverse[Gram], Dot[KphiT, Vraw]]];
AssertZero["ngq_step07_kernel_span_projection", FullSimplify[VwLHS - Dot[Kphi, cwVec]]];
