DeclarePositive["Kvar"];
gaussInt = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
fourierRHS = Exp[(1/2)*Kvar*Jcurr^2];
AssertZero["step04_gaussian_fourier_mgf", FullSimplify[gaussInt - fourierRHS]];
Jvec = {{J1}, {J2}, {J3}};
Kgram = {{K11, K12, K13}, {K12, K22, K23}, {K13, K23, K33}};
Scompact = -(1/2)*Dot[Transpose[Jvec], Kgram, Jvec][[1,1]];
Sexplicit = -(1/2)*(K11*J1^2 + 2*K12*J1*J2 + 2*K13*J1*J3 + K22*J2^2 + 2*K23*J2*J3 + K33*J3^2);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
