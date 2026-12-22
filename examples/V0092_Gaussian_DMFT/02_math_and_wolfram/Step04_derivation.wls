DeclarePositive["Kvar"];
mgfIntegral = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
mgfTarget = Exp[(1/2)*Kvar*Jcurr^2];
AssertZero["step04_gaussian_fourier_mgf", Simplify[mgfIntegral - mgfTarget]];
Scompact = -(1/2)*(J1*J1*K11 + 2*J1*J2*K12 + 2*J1*J3*K13 + 2*J1*J4*K14 + J2*J2*K22 + 2*J2*J3*K23 + 2*J2*J4*K24 + J3*J3*K33 + 2*J3*J4*K34 + J4*J4*K44);
Sexplicit = -(1/2)*J1*J1*K11 - J1*J2*K12 - J1*J3*K13 - J1*J4*K14 - (1/2)*J2*J2*K22 - J2*J3*K23 - J2*J4*K24 - (1/2)*J3*J3*K33 - J3*J4*K34 - (1/2)*J4*J4*K44;
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
