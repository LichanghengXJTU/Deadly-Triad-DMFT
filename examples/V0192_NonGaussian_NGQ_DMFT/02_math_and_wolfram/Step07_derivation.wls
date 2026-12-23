DeclarePositive["f11", "f12", "f21", "f22", "p1", "p2", "Ndim"];
PhiMat = {{f11, f12}, {f21, f22}};
Kphi = Dot[PhiMat, Transpose[PhiMat]]/Ndim;
wVec = {{p1}, {p2}};
VwLHS = Dot[PhiMat, wVec]/Sqrt[Ndim];
cwVec = Dot[Inverse[Kphi], VwLHS];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
