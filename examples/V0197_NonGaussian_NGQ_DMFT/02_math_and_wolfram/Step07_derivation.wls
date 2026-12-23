Ndim = 2;
PhiMat = {{f11, f12}, {f21, f22}};
cwVec = {{cw1}, {cw2}};
Kphi = (1/Ndim)*Dot[PhiMat, Transpose[PhiMat]];
wVec = (1/Sqrt[Ndim])*Dot[Transpose[PhiMat], cwVec];
VwLHS = (1/Sqrt[Ndim])*Dot[PhiMat, wVec];
VwRHS = Dot[Kphi, cwVec];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - VwRHS]];
