DeclarePositive["Kvar"];
gaussint = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
AssertZero["step04_gaussian_fourier_mgf", Simplify[gaussint - Exp[(1/2)*Kvar*Jcurr^2]]];
Kmat = {{K11, K12, K13, K14}, {K21, K22, K23, K24}, {K31, K32, K33, K34}, {K41, K42, K43, K44}};
Jvec = {{J1}, {J2}, {J3}, {J4}};
Qform = Dot[Transpose[Jvec], Kmat, Jvec];
Scompact = -(1/2)*Qform[[1,1]];
Sexplicit = -(1/2)*(K11*J1^2 + K12*J1*J2 + K13*J1*J3 + K14*J1*J4 + K21*J1*J2 + K22*J2^2 + K23*J2*J3 + K24*J2*J4 + K31*J1*J3 + K32*J2*J3 + K33*J3^2 + K34*J3*J4 + K41*J1*J4 + K42*J2*J4 + K43*J3*J4 + K44*J4^2);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
