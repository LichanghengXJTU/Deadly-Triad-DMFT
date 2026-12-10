DeclarePositive["Kvar"];
mgfLHS = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
mgfRHS = Exp[(1/2)*Kvar*Jcurr^2];
AssertZero["step04_gaussian_fourier_mgf", FullSimplify[mgfLHS - mgfRHS]];
Scompact = -(1/2)*(J1*(K11*J1 + K12*J2 + K13*J3 + K14*J4) + J2*(K21*J1 + K22*J2 + K23*J3 + K24*J4) + J3*(K31*J1 + K32*J2 + K33*J3 + K34*J4) + J4*(K41*J1 + K42*J2 + K43*J3 + K44*J4));
Sexplicit = -(1/2)*K11*J1^2 - (1/2)*K22*J2^2 - (1/2)*K33*J3^2 - (1/2)*K44*J4^2 - (1/2)*(K12 + K21)*J1*J2 - (1/2)*(K13 + K31)*J1*J3 - (1/2)*(K14 + K41)*J1*J4 - (1/2)*(K23 + K32)*J2*J3 - (1/2)*(K24 + K42)*J2*J4 - (1/2)*(K34 + K43)*J3*J4;
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
