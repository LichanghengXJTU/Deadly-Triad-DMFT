DeclarePositive["p1", "p2"];
Ndim = 2;
PhiRows = {{p1, 0}, {0, p2}};
wVec = {{w1}, {w2}};
GramPhi = Dot[PhiRows, Transpose[PhiRows]];
Kphi = (1/Ndim)*GramPhi;
VwLHS = (1/Sqrt[Ndim])*Dot[PhiRows, wVec];
cwVec = Sqrt[Ndim]*Dot[Inverse[GramPhi], Dot[PhiRows, wVec]];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
