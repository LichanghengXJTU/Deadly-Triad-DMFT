DeclarePositive["Kvar"];
mgfLHS = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
mgfRHS = Exp[(1/2)*Kvar*Jcurr^2];
AssertZero["step04_gaussian_fourier_mgf", Simplify[mgfLHS - mgfRHS]];
Scompact = -(1/2)*(J1*(G11*J1 + G12*J2 + G13*J3 + G14*J4) + J2*(G12*J1 + G22*J2 + G23*J3 + G24*J4) + J3*(G13*J1 + G23*J2 + G33*J3 + G34*J4) + J4*(G14*J1 + G24*J2 + G34*J3 + G44*J4));
Sexplicit = -(1/2)*(G11*J1^2 + G22*J2^2 + G33*J3^2 + G44*J4^2 + 2*G12*J1*J2 + 2*G13*J1*J3 + 2*G14*J1*J4 + 2*G23*J2*J3 + 2*G24*J2*J4 + 2*G34*J3*J4);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
