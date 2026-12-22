Kphi = {{k11, k12}, {k21, k22}};
cwVec = {{cw1}, {cw2}};
wVec = Dot[Kphi, cwVec];
GramPhi = Dot[Transpose[Kphi], Kphi];
VwLHS = Dot[Kphi, Inverse[GramPhi], Transpose[Kphi], wVec];
AssertZero["ngq_step07_kernel_span_projection", Simplify[Together[VwLHS - Dot[Kphi, cwVec]]]];
