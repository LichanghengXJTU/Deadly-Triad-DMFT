DeclarePositive["Kvar"];
mgfIntegral = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
mgfClosed = Exp[(1/2)*Kvar*Jcurr^2];
AssertZero["step04_gaussian_fourier_mgf", Simplify[mgfIntegral - mgfClosed]];
Scompact = -(1/2)*(J1^2*K11 + J2^2*K22 + J3^2*K33 + 2*J1*J2*K12 + 2*J1*J3*K13 + 2*J2*J3*K23);
Sexplicit = -(1/2)*(J1*J1*K11 + J2*J2*K22 + J3*J3*K33 + J1*J2*K12 + J2*J1*K21 + J1*J3*K13 + J3*J1*K31 + J2*J3*K23 + J3*J2*K32);
SexplicitSym = Sexplicit /. {K21 -> K12, K31 -> K13, K32 -> K23};
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - SexplicitSym]];
