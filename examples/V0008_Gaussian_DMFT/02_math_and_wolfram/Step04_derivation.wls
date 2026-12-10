DeclarePositive["Kvar"];
mgfLHS = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
mgfRHS = Exp[(1/2)*Kvar*Jcurr^2];
AssertZero["step04_gaussian_fourier_mgf", Simplify[mgfLHS - mgfRHS]];
Jvec = {{J1}, {J2}, {J3}, {J4}};
Kmat = {{K11, K12, K13, K14}, {K21, K22, K23, K24}, {K31, K32, K33, K34}, {K41, K42, K43, K44}};
Scompact = -(1/2)*Dot[Transpose[Jvec], Kmat, Jvec][[1, 1]];
Sexplicit = -(1/2)*J1*K11*J1 - (1/2)*J1*K12*J2 - (1/2)*J1*K13*J3 - (1/2)*J1*K14*J4 - (1/2)*J2*K21*J1 - (1/2)*J2*K22*J2 - (1/2)*J2*K23*J3 - (1/2)*J2*K24*J4 - (1/2)*J3*K31*J1 - (1/2)*J3*K32*J2 - (1/2)*J3*K33*J3 - (1/2)*J3*K34*J4 - (1/2)*J4*K41*J1 - (1/2)*J4*K42*J2 - (1/2)*J4*K43*J3 - (1/2)*J4*K44*J4;
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
