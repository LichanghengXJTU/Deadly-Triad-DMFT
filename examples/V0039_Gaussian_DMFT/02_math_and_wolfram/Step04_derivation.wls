DeclarePositive["Kvar"];
gaussIntegral = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
gaussMGF = Exp[(1/2)*Kvar*Jcurr^2];
AssertZero["step04_gaussian_fourier_mgf", FullSimplify[gaussIntegral - gaussMGF]];
Jvec = {{J1}, {J2}, {J3}, {J4}};
Kmat = {{K11, K12, K13, K14}, {K12, K22, K23, K24}, {K13, K23, K33, K34}, {K14, K24, K34, K44}};
Scompact = -(1/2)*(Dot[Transpose[Jvec], Kmat, Jvec][[1, 1]]);
Sexplicit = -(1/2)*K11*J1^2 - K12*J1*J2 - K13*J1*J3 - K14*J1*J4 - (1/2)*K22*J2^2 - K23*J2*J3 - K24*J2*J4 - (1/2)*K33*J3^2 - K34*J3*J4 - (1/2)*K44*J4^2;
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
