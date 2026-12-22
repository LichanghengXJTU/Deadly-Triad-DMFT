DeclarePositive["Ndim"];
PhiMat = {{p11, p12}, {p21, p22}};
cwVec = {{cc1}, {cc2}};
wVec = (1/Sqrt[Ndim])*Dot[Transpose[PhiMat], cwVec];
VwLHS = (1/Sqrt[Ndim])*Dot[PhiMat, wVec];
Kphi = (1/Ndim)*Dot[PhiMat, Transpose[PhiMat]];
RHS = Dot[Kphi, cwVec];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - RHS]];
