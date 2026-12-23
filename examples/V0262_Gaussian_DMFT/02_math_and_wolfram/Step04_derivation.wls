DeclarePositive["Kvar"];
mgfIntegral = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
AssertZero["step04_gaussian_fourier_mgf", Simplify[mgfIntegral - Exp[(1/2)*Kvar*Jcurr^2]]];
Kmat = {{2 + x1^2, 1 + x1*x2, 1 + x1*x3, 1 + x1*x4}, {1 + x2*x1, 2 + x2^2, 1 + x2*x3, 1 + x2*x4}, {1 + x3*x1, 1 + x3*x2, 2 + x3^2, 1 + x3*x4}, {1 + x4*x1, 1 + x4*x2, 1 + x4*x3, 2 + x4^2}};
Jvec = {{J1}, {J2}, {J3}, {J4}};
Scompact = -(1/2)*Dot[Transpose[Jvec], Kmat, Jvec][[1, 1]];
Sexplicit = -(1/2)*((2 + x1^2)*J1^2 + (2 + x2^2)*J2^2 + (2 + x3^2)*J3^2 + (2 + x4^2)*J4^2 + 2*(1 + x1*x2)*J1*J2 + 2*(1 + x1*x3)*J1*J3 + 2*(1 + x1*x4)*J1*J4 + 2*(1 + x2*x3)*J2*J3 + 2*(1 + x2*x4)*J2*J4 + 2*(1 + x3*x4)*J3*J4);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
