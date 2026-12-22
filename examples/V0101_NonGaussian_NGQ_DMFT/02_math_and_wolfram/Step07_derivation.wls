PhiMat = {{phi11, phi12}, {phi21, phi22}};
cwVec = {{cw1}, {cw2}};
Ndim = Nval;
Kphi = Dot[PhiMat, Transpose[PhiMat]]/Ndim;
wVec = Dot[Transpose[PhiMat], cwVec]/Sqrt[Ndim];
VwLHS = Dot[PhiMat, wVec]/Sqrt[Ndim];
AssertZero["ngq_step07_kernel_span_projection", Simplify[Expand[VwLHS - Dot[Kphi, cwVec]]]];
