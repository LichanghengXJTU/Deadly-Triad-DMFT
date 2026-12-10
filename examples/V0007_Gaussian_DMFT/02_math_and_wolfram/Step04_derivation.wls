DeclarePositive["Kvar"];
gaussIntegral = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
AssertZero["step04_gaussian_fourier_mgf", Simplify[gaussIntegral - Exp[(1/2)*Kvar*Jcurr^2]]];
Kgram = {{k11, k12, k13}, {k12, k22, k23}, {k13, k23, k33}};
Jvec = {{J1}, {J2}, {J3}};
quadgram = Dot[Transpose[Jvec], Kgram, Jvec][[1, 1]];
Scompact = -(1/2)*quadgram;
Sexplicit = -(1/2)*(k11*J1^2 + 2*k12*J1*J2 + 2*k13*J1*J3 + k22*J2^2 + 2*k23*J2*J3 + k33*J3^2);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
