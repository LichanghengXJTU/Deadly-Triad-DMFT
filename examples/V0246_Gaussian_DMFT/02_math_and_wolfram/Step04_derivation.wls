DeclarePositive["Kvar"];
gaussInt = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
AssertZero["step04_gaussian_fourier_mgf", Simplify[gaussInt - Exp[(1/2)*Kvar*Jcurr^2]]];
Jvec = {{J1}, {J2}, {J3}};
Kmat = {{K11, K12, 0}, {K12, K22, 0}, {0, 0, K33}};
gram = Dot[Transpose[Jvec], Kmat, Jvec];
Scompact = -(1/2)*gram[[1, 1]];
Sexplicit = -(1/2)*(K11*J1^2 + 2*K12*J1*J2 + K22*J2^2 + K33*J3^2);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
