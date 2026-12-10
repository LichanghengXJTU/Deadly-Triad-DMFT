DeclarePositive["Kvar"];
mgfLHS = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
mgfRHS = Exp[(1/2)*Kvar*Jcurr^2];
AssertZero["step04_gaussian_fourier_mgf", FullSimplify[mgfLHS - mgfRHS]];
Kmat = {{K11, K12, K13}, {K12, K22, K23}, {K13, K23, K33}};
Jvec = {{J1}, {J2}, {J3}};
Scompact = -(1/2)*Dot[Transpose[Jvec], Kmat, Jvec][[1, 1]];
Sexplicit = -(1/2)*J1*K11*J1 - J1*K12*J2 - J1*K13*J3 - (1/2)*J2*K22*J2 - J2*K23*J3 - (1/2)*J3*K33*J3;
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
