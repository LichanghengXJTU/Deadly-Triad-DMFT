DeclarePositive["Kvar"];
mgfint = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
AssertZero["step04_gaussian_fourier_mgf", Simplify[mgfint - Exp[(1/2)*Kvar*Jcurr^2]]];
Scompact = -(1/2)*(J1*(K11*J1 + K12*J2 + K13*J3 + K14*J4) + J2*(K21*J1 + K22*J2 + K23*J3 + K24*J4) + J3*(K31*J1 + K32*J2 + K33*J3 + K34*J4) + J4*(K41*J1 + K42*J2 + K43*J3 + K44*J4));
Sexplicit = -(K11*J1^2)/2 - K12*J1*J2/2 - K13*J1*J3/2 - K14*J1*J4/2 - K21*J2*J1/2 - K22*J2^2/2 - K23*J2*J3/2 - K24*J2*J4/2 - K31*J3*J1/2 - K32*J3*J2/2 - K33*J3^2/2 - K34*J3*J4/2 - K41*J4*J1/2 - K42*J4*J2/2 - K43*J4*J3/2 - K44*J4^2/2;
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
