DeclarePositive["Kvar"];
mgfIntegral = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
AssertZero["step04_gaussian_fourier_mgf", Simplify[mgfIntegral - Exp[(1/2)*Kvar*Jcurr^2]]];
Jvec = {{J1}, {J2}, {J3}};
Jrow = Transpose[Jvec];
Kmat = {{K11, K12, K13}, {K21, K22, K23}, {K31, K32, K33}};
Scompact = -(1/2)*Dot[Jrow, Kmat, Jvec][[1, 1]];
Sexplicit = -(1/2)*(K11*J1*J1 + K12*J1*J2 + K13*J1*J3 + K21*J2*J1 + K22*J2*J2 + K23*J2*J3 + K31*J3*J1 + K32*J3*J2 + K33*J3*J3);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
