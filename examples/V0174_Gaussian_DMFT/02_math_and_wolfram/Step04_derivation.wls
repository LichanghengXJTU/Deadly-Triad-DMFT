DeclarePositive["Kvar"];
mgfintegral = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
AssertZero["step04_gaussian_fourier_mgf", Simplify[mgfintegral - Exp[(1/2)*Kvar*Jcurr^2]]];
J1 = Jphi;
J2 = Jphip;
J3 = Jpsi;
Scompact = -(1/2)*(J1*(K11*J1 + K12*J2 + K13*J3) + J2*(K12*J1 + K22*J2 + K23*J3) + J3*(K13*J1 + K23*J2 + K33*J3));
Sexplicit = -(1/2)*(J1^2*K11 + J2^2*K22 + J3^2*K33 + 2*J1*J2*K12 + 2*J1*J3*K13 + 2*J2*J3*K23);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
