cwVec = {{cw1}, {cw2}};
w1 = g11*cw1 + g12*cw2;
w2 = g21*cw1 + g22*cw2;
Kphi = {{g11^2 + g21^2, g11*g12 + g21*g22}, {g11*g12 + g21*g22, g12^2 + g22^2}};
VwLHS = {{g11*w1 + g21*w2}, {g12*w1 + g22*w2}};
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
Umat = {{0,u12},{0,0}};
LUmat = {{v11,0},{v21,v22}};
AssertZero["step07_causal_response_support", Simplify[Tr[Dot[Transpose[LUmat],Umat]]]];
