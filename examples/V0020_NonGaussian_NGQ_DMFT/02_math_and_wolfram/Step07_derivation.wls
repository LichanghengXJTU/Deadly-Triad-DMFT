Kphi = {{k11, k12}, {k21, k22}};
KphiT = Transpose[Kphi];
Gram = Dot[KphiT, Kphi];
VwMat = {{v1}, {v2}};
Pspan = Dot[Kphi, Inverse[Gram], KphiT];
VwLHS = Dot[Pspan, VwMat];
cwVec = Dot[Inverse[Gram], KphiT, VwMat];
AssertZero["ngq_step07_kernel_span_projection", FullSimplify[VwLHS - Dot[Kphi, cwVec]]];
