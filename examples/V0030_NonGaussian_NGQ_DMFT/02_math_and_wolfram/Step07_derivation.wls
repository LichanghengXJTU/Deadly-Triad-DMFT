DeclarePositive["k11", "k22"];
Kphi = {{k11, 0}, {0, k22}};
cwVec = {{c1}, {c2}};
KphiT = Transpose[Kphi];
Kgram = Dot[KphiT, Kphi];
KgramInv = Inverse[Kgram];
Vraw = Dot[KphiT, Dot[Kphi, cwVec]];
VwLHS = Dot[Kphi, KgramInv, Vraw];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
