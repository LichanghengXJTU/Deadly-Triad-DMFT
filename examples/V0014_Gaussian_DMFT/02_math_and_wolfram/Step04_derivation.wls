DeclarePositive["Kvar"];
gaussIntegral = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
mgfRHS = Exp[(1/2)*Kvar*Jcurr^2];
AssertZero["step04_gaussian_fourier_mgf", Simplify[gaussIntegral - mgfRHS]];
Jvec = {{J1}, {J2}, {J3}, {J4}};
Gram = {{G11, G12, G13, G14}, {G12, G22, G23, G24}, {G13, G23, G33, G34}, {G14, G24, G34, G44}};
Scompact = -(1/2)*Dot[Transpose[Jvec], Gram, Jvec][[1, 1]];
Sexplicit = -(1/2)*J1^2*G11 - J1*J2*G12 - J1*J3*G13 - J1*J4*G14 - (1/2)*J2^2*G22 - J2*J3*G23 - J2*J4*G24 - (1/2)*J3^2*G33 - J3*J4*G34 - (1/2)*J4^2*G44;
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
