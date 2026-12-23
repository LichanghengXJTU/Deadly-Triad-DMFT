DeclarePositive["Kvar"];
Icurr = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
AssertZero["step04_gaussian_fourier_mgf", Simplify[Icurr - Exp[(1/2)*Kvar*Jcurr^2]]];
Ggram = {{G11, G12, G13, G14}, {G12, G22, G23, G24}, {G13, G23, G33, G34}, {G14, G24, G34, G44}};
Jvec = {{J1}, {J2}, {J3}, {J4}};
Scompact = -(1/2)*Dot[Transpose[Jvec], Ggram, Jvec][[1, 1]];
Sexplicit = -(1/2)*(G11*J1^2 + 2*G12*J1*J2 + 2*G13*J1*J3 + 2*G14*J1*J4 + G22*J2^2 + 2*G23*J2*J3 + 2*G24*J2*J4 + G33*J3^2 + 2*G34*J3*J4 + G44*J4^2);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
