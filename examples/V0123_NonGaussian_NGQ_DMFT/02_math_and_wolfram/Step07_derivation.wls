Kphi = {{kphi11, kphi12}, {kphi12, kphi22}};
cwVec = {{cw1}, {cw2}};
VwLHS = {{kphi11*cw1 + kphi12*cw2}, {kphi12*cw1 + kphi22*cw2}};
VwRHS = Dot[Kphi, cwVec];
AssertZero["ngq_step07_kernel_span_projection", Expand[VwLHS - VwRHS]];
