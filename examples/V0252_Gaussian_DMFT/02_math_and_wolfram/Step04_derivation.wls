DeclarePositive["Kvar"];
GaussLHS = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
GaussRHS = Exp[(1/2)*Kvar*Jcurr^2];
AssertZero["step04_gaussian_fourier_mgf", Simplify[GaussLHS - GaussRHS]];
Kmat = {{2 + x1^2, 1 + x1*x2 + d12, 1 + x1*x3 + d13}, {1 + x1*x2 + d12, 2 + x2^2, 1 + x2*x3 + d23}, {1 + x1*x3 + d13, 1 + x2*x3 + d23, 2 + x3^2}};
Jvec = {{J1}, {J2}, {J3}};
Scompact = -(1/2)*(Dot[Transpose[Jvec], Kmat, Jvec][[1, 1]]);
Sexplicit = -(1/2)*((2 + x1^2)*J1^2 + (2 + x2^2)*J2^2 + (2 + x3^2)*J3^2 + 2*(1 + x1*x2 + d12)*J1*J2 + 2*(1 + x1*x3 + d13)*J1*J3 + 2*(1 + x2*x3 + d23)*J2*J3);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
