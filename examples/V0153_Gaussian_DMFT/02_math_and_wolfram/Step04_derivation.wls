DeclarePositive["Kvar"];
gaussIntegral = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
gaussMGF = Exp[(1/2)*Kvar*Jcurr^2];
AssertZero["step04_gaussian_fourier_mgf", Simplify[gaussIntegral - gaussMGF]];
Kmat = {{k11, k12, k13, k14}, {k12, k22, k23, k24}, {k13, k23, k33, k34}, {k14, k24, k34, k44}};
Jvec = {{J1}, {J2}, {J3}, {J4}};
Scompact = -(1/2)*Dot[Transpose[Jvec], Kmat, Jvec][[1, 1]];
Sexplicit = -(1/2)*(k11*J1^2 + 2*k12*J1*J2 + 2*k13*J1*J3 + 2*k14*J1*J4 + k22*J2^2 + 2*k23*J2*J3 + 2*k24*J2*J4 + k33*J3^2 + 2*k34*J3*J4 + k44*J4^2);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
