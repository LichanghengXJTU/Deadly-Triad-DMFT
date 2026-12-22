DeclarePositive["Ndim", "p11", "p12", "p21", "p22"];
Kphi = {{(p11^2 + p12^2)/Ndim, (p11*p21 + p12*p22)/Ndim}, {(p21*p11 + p22*p12)/Ndim, (p21^2 + p22^2)/Ndim}};
cwVec = {{c1}, {c2}};
w1 = (p11*c1 + p21*c2)/Sqrt[Ndim];
w2 = (p12*c1 + p22*c2)/Sqrt[Ndim];
VwLHS = {{(p11*w1 + p12*w2)/Sqrt[Ndim]}, {(p21*w1 + p22*w2)/Sqrt[Ndim]}};
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - Dot[Kphi, cwVec]]];
