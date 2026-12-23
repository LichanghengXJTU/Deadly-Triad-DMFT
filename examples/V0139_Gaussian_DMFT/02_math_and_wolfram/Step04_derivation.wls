DeclarePositive["Kvar"];
mgfval = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
AssertZero["step04_gaussian_fourier_mgf", Simplify[mgfval - Exp[(1/2)*Kvar*Jcurr^2]]];
Gmat = {{G11, G12, G13}, {G21, G22, G23}, {G31, G32, G33}};
Jcol = {{J1}, {J2}, {J3}};
Scompact = -(1/2)*(Dot[Transpose[Jcol], Gmat, Jcol])[[1,1]];
Sexplicit = -(1/2)*(G11*J1^2 + G12*J1*J2 + G13*J1*J3 + G21*J2*J1 + G22*J2^2 + G23*J2*J3 + G31*J3*J1 + G32*J3*J2 + G33*J3^2);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
