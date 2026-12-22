DeclarePositive["Kvar"];
mgfIntegral = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
AssertZero["step04_gaussian_fourier_mgf", FullSimplify[mgfIntegral - Exp[(1/2)*Kvar*Jcurr^2]]];
K11 = 2 + x1^2;
K22 = 2 + x2^2;
K12 = 1 + x1*x2;
Scompact = -(1/2)*(J1*(K11*J1 + K12*J2) + J2*(K12*J1 + K22*J2) + J3*(K11*J3 + K12*J4) + J4*(K12*J3 + K22*J4));
Sexplicit = -(1/2)*(K11*J1^2 + K22*J2^2 + 2*K12*J1*J2 + K11*J3^2 + K22*J4^2 + 2*K12*J3*J4);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
