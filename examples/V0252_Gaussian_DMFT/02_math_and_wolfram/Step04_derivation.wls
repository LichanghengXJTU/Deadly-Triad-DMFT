DeclarePositive["Kvar"];
FourierIntegral = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) + I*Jcurr*g], {g, -Infinity, Infinity}];
FourierMGF = Exp[-Kvar*Jcurr^2/2];
AssertZero["step04_gaussian_fourier_mgf", Simplify[FourierIntegral - FourierMGF]];
Scompact = -(1/2)*(J1*(K11*J1 + K12*J2 + K13*J3) + J2*(K21*J1 + K22*J2 + K23*J3) + J3*(K31*J1 + K32*J2 + K33*J3));
Sexplicit = -(1/2)*(K11*J1^2 + K22*J2^2 + K33*J3^2 + (K12 + K21)*J1*J2 + (K13 + K31)*J1*J3 + (K23 + K32)*J2*J3);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
