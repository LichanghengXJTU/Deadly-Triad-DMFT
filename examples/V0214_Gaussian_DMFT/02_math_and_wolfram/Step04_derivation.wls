DeclarePositive["Kvar"];
mgfLHS = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
mgfRHS = Exp[(1/2)*Kvar*Jcurr^2];
AssertZero["step04_gaussian_fourier_mgf", Simplify[mgfLHS - mgfRHS]];
Kgram = {{K11, K12, K13, K14}, {K21, K22, K23, K24}, {K31, K32, K33, K34}, {K41, K42, K43, K44}};
Jvec = {{J1}, {J2}, {J3}, {J4}};
Scompact = -(1/2)*Dot[Transpose[Jvec], Kgram, Jvec][[1, 1]];
Sexplicit = -(1/2)*(K11*J1^2 + K22*J2^2 + K33*J3^2 + K44*J4^2) - ((K12 + K21)/2)*J1*J2 - ((K13 + K31)/2)*J1*J3 - ((K14 + K41)/2)*J1*J4 - ((K23 + K32)/2)*J2*J3 - ((K24 + K42)/2)*J2*J4 - ((K34 + K43)/2)*J3*J4;
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
