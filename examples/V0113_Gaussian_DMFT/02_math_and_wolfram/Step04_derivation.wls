DeclarePositive["Kvar"];
FourierIntegral = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
AssertZero["step04_gaussian_fourier_mgf", Simplify[FourierIntegral - Exp[(1/2)*Kvar*Jcurr^2]]];
Jvec = {{J1}, {J2}, {J3}};
Gmat = {{g11, g12, g13}, {g12, g22, g23}, {g13, g23, g33}};
QuadForm = Dot[Transpose[Jvec], Gmat, Jvec];
Scompact = -(1/2)*QuadForm[[1, 1]];
Sexplicit = -(1/2)*(g11*J1^2 + g22*J2^2 + g33*J3^2 + 2*g12*J1*J2 + 2*g13*J1*J3 + 2*g23*J2*J3);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
