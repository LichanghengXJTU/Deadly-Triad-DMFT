DeclarePositive["Kvar"];
mgfLHS = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
mgfRHS = Exp[(1/2)*Kvar*Jcurr^2];
AssertZero["step04_gaussian_fourier_mgf", Simplify[mgfLHS - mgfRHS]];
Jvec = {{J1}, {J2}};
GramCrit = {{K11, K12}, {K12, K22}};
Scompact = -(1/2)*(Dot[Transpose[Jvec], GramCrit, Jvec][[1,1]] + K33*J3^2);
Sexplicit = -(1/2)*(K11*J1^2 + K12*J1*J2 + K12*J2*J1 + K22*J2^2 + K33*J3^2);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
