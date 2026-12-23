DeclarePositive["Kvar"];
gaussianInt = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
AssertZero["step04_gaussian_fourier_mgf", Simplify[gaussianInt - Exp[(1/2)*Kvar*Jcurr^2]]];
Jvec = {{J1}, {J2}, {J3}, {J4}};
Kgram = {{K11, K12, K13, K14}, {K21, K22, K23, K24}, {K31, K32, K33, K34}, {K41, K42, K43, K44}};
ScalarQuad = Dot[Transpose[Jvec], Kgram, Jvec][[1, 1]];
Scompact = -(1/2)*ScalarQuad;
Sexplicit = -(1/2)*(K11*J1*J1 + K12*J1*J2 + K13*J1*J3 + K14*J1*J4 + K21*J2*J1 + K22*J2*J2 + K23*J2*J3 + K24*J2*J4 + K31*J3*J1 + K32*J3*J2 + K33*J3*J3 + K34*J3*J4 + K41*J4*J1 + K42*J4*J2 + K43*J4*J3 + K44*J4*J4);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
