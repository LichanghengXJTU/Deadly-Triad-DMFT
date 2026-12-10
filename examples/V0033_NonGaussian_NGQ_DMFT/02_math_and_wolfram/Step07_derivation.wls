Kphi = {{k11, k12}, {k21, k22}};
cwVec = {{cw1}, {cw2}};
VwLHS = cwVec[[1, 1]]*{{Kphi[[1, 1]]}, {Kphi[[2, 1]]}} + cwVec[[2, 1]]*{{Kphi[[1, 2]]}, {Kphi[[2, 2]]}};
Kcw = Dot[Kphi, cwVec];
diffMat = VwLHS - Kcw;
AssertZero["ngq_step07_kernel_span_projection", Simplify[Tr[Dot[Transpose[diffMat], diffMat]]]];
