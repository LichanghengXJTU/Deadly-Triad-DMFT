DeclarePositive["Kvar"];
GaussInt = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
AssertZero["step04_gaussian_fourier_mgf", Simplify[GaussInt - Exp[(1/2)*Kvar*Jcurr^2]]];
Gram = {{G11, G12, G13}, {G12, G22, G23}, {G13, G23, G33}};
Jvec = {{J1}, {J2}, {J3}};
QuadForm = Dot[Transpose[Jvec], Gram, Jvec];
Scompact = -(1/2)*QuadForm[[1, 1]];
Sexplicit = -(1/2)*(G11*J1^2 + G22*J2^2 + G33*J3^2 + 2*G12*J1*J2 + 2*G13*J1*J3 + 2*G23*J2*J3);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
