DeclarePositive["Kvar"];
gfourier = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) + I*Jcurr*g], {g, -Infinity, Infinity}];
AssertZero["step04_gaussian_fourier_mgf", Simplify[gfourier - Exp[-Kvar*Jcurr^2/2]]];
Jvec = {{J1}, {J2}, {J3}};
Grammat = {{g11, g12, g13}, {g12, g22, g23}, {g13, g23, g33}};
Qgram = Dot[Transpose[Jvec], Grammat, Jvec];
Scompact = -(1/2)*Qgram[[1, 1]];
Sexplicit = -(1/2)*(J1^2*g11 + J2^2*g22 + J3^2*g33 + 2*J1*J2*g12 + 2*J1*J3*g13 + 2*J2*J3*g23);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
