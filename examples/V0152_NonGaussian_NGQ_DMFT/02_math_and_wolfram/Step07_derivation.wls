DeclarePositive["Ndim", "f11", "f12", "f21", "f22", "cw1", "cw2"];
PhiMat = {{f11, f21}, {f12, f22}};
cwVec = {{cw1}, {cw2}};
FieldAtStates = (1/Ndim)*Dot[PhiMat, Dot[Transpose[PhiMat], cwVec]];
Kphi = (1/Ndim)*Dot[PhiMat, Transpose[PhiMat]];
KernelProjection = Dot[Kphi, cwVec];
AssertZero["ngq_step07_kernel_span_projection", Simplify[FieldAtStates - KernelProjection]];
