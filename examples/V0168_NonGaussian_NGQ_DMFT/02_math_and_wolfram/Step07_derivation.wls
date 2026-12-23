DeclarePositive["a1", "a2", "b1", "b2", "cw1", "cw2", "Ndim"];
phiVec1 = {{a1}, {a2}};
phiVec2 = {{b1}, {b2}};
wproj = (cw1*phiVec1 + cw2*phiVec2)/Sqrt[Ndim];
VwLHS = {{(a1*wproj[[1,1]] + a2*wproj[[2,1]])/Sqrt[Ndim]}, {(b1*wproj[[1,1]] + b2*wproj[[2,1]])/Sqrt[Ndim]}};
Kphi = {{(a1^2 + a2^2)/Ndim, (a1*b1 + a2*b2)/Ndim}, {(a1*b1 + a2*b2)/Ndim, (b1^2 + b2^2)/Ndim}};
cwVec = {{cw1}, {cw2}};
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
