DeclarePositive["Kvar"];
mgfIntegral = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
AssertZero["step04_gaussian_fourier_mgf", Simplify[mgfIntegral - Exp[(1/2)*Kvar*Jcurr^2]]];
Scompact = -(1/2)*(J1^2*K11 + 2*J1*J2*K12 + 2*J1*J3*K13 + J2^2*K22 + 2*J2*J3*K23 + J3^2*K33);
Sexplicit = -(1/2)*J1^2*K11 - J1*J2*K12 - J1*J3*K13 - (1/2)*J2^2*K22 - J2*J3*K23 - (1/2)*J3^2*K33;
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
