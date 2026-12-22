DeclarePositive["Kvar"];
gaussIntegral = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
AssertZero["step04_gaussian_fourier_mgf", Simplify[gaussIntegral - Exp[(1/2)*Kvar*Jcurr^2]]];
Gmatrix = {{g11, g12, g13}, {g12, g22, g23}, {g13, g23, g33}};
Jvec = {{J1}, {J2}, {J3}};
Scompact = -(1/2)*(Dot[Transpose[Jvec], Gmatrix, Jvec][[1, 1]]);
Sexplicit = -(1/2)*(g11*J1^2 + 2*g12*J1*J2 + 2*g13*J1*J3 + g22*J2^2 + 2*g23*J2*J3 + g33*J3^2);
AssertZero["step04_bilinear_current_expansion", Expand[Scompact - Sexplicit]];
