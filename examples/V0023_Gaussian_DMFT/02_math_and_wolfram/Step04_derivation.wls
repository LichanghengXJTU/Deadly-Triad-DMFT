DeclarePositive["Kvar"];
lhsMGF = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
rhsMGF = Exp[(1/2)*Kvar*Jcurr^2];
AssertZero["step04_gaussian_fourier_mgf", Simplify[lhsMGF - rhsMGF]];
Scompact = -(1/2)*(G11*J1^2 + 2*G12*J1*J2 + 2*G13*J1*J3 + G22*J2^2 + 2*G23*J2*J3 + G33*J3^2);
Sexplicit = -(1/2)*G11*J1^2 - G12*J1*J2 - G13*J1*J3 - (1/2)*G22*J2^2 - G23*J2*J3 - (1/2)*G33*J3^2;
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
