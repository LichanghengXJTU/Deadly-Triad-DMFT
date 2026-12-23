DeclarePositive["Kvar"];
gaussianIntegral = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
gaussianMGF = Exp[(1/2)*Kvar*Jcurr^2];
AssertZero["step04_gaussian_fourier_mgf", Simplify[gaussianIntegral - gaussianMGF]];
Scompact = -(1/2)*(K11*J1^2 + 2*K12*J1*J2 + 2*K13*J1*J3 + K22*J2^2 + 2*K23*J2*J3 + K33*J3^2);
Sexplicit = -(1/2)*K11*J1*J1 - K12*J1*J2 - K13*J1*J3 - (1/2)*K22*J2*J2 - K23*J2*J3 - (1/2)*K33*J3*J3;
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
