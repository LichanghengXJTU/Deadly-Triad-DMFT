phia = {{p1}, {p2}};
phib = {{q1}, {q2}};
Ndim = N1;
Kphi = {{Dot[Transpose[phia], phia][[1, 1]]/Ndim, Dot[Transpose[phia], phib][[1, 1]]/Ndim}, {Dot[Transpose[phib], phia][[1, 1]]/Ndim, Dot[Transpose[phib], phib][[1, 1]]/Ndim}};
cwVec = {{cw1}, {cw2}};
wProj = (cw1*phia + cw2*phib)/Sqrt[Ndim];
VwLHS = {{Dot[Transpose[phia], wProj][[1, 1]]/Sqrt[Ndim]}, {Dot[Transpose[phib], wProj][[1, 1]]/Sqrt[Ndim]}};
VwRHS = Dot[Kphi, cwVec];
AssertZero["ngq_step07_kernel_span_projection", Simplify[VwLHS - VwRHS]];
