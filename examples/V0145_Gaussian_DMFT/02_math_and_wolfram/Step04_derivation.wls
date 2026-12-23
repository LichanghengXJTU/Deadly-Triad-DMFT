DeclarePositive["Kvar"];
DeclarePositive["Jcurr"];
mgfLHS = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
AssertZero["step04_gaussian_fourier_mgf", Simplify[mgfLHS - Exp[(1/2)*Kvar*Jcurr^2]]];
Jvec = {{j1}, {j2}, {j3}, {j4}};
Kmat = {{k11, k12, k13, k14}, {k12, k22, k23, k24}, {k13, k23, k33, k34}, {k14, k24, k34, k44}};
Scompact = -(1/2)*Dot[Transpose[Jvec], Kmat, Jvec][[1, 1]];
Sexplicit = -(1/2)*(k11*j1^2 + k22*j2^2 + k33*j3^2 + k44*j4^2 + 2*k12*j1*j2 + 2*k13*j1*j3 + 2*k14*j1*j4 + 2*k23*j2*j3 + 2*k24*j2*j4 + 2*k34*j3*j4);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
