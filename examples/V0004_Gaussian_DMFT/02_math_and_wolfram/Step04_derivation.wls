DeclarePositive["Kvar"];
gaussLHS = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
gaussRHS = Exp[(1/2)*Kvar*Jcurr^2];
AssertZero["step04_gaussian_fourier_mgf", Simplify[gaussLHS - gaussRHS]];
Jvec = {{J1}, {J2}, {J3}, {J4}};
Kmat = {{K11, K12, K13, K14}, {K12, K22, K23, K24}, {K13, K23, K33, K34}, {K14, K24, K34, K44}};
Scompact = -(1/2)*Dot[Transpose[Jvec], Kmat, Jvec][[1, 1]];
Sexplicit = -(1/2)*(J1^2*K11 + J2^2*K22 + J3^2*K33 + J4^2*K44 + 2*J1*J2*K12 + 2*J1*J3*K13 + 2*J1*J4*K14 + 2*J2*J3*K23 + 2*J2*J4*K24 + 2*J3*J4*K34);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
