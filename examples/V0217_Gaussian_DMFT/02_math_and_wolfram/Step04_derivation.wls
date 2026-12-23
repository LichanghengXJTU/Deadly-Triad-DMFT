DeclarePositive["Kvar"];
gaussMGF = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
AssertZero["step04_gaussian_fourier_mgf", Simplify[gaussMGF - Exp[(1/2)*Kvar*Jcurr^2]]];
Jvec = {{J1}, {J2}, {J3}};
GramMat = {{K11, K12, K13}, {K21, K22, K23}, {K31, K32, K33}};
Smat = (-(1/2))*Dot[Transpose[Jvec], GramMat, Jvec];
Scompact = Smat[[1,1]];
Sexplicit = (-(1/2))*(J1^2*K11 + J1*J2*K12 + J1*J3*K13 + J2*J1*K21 + J2^2*K22 + J2*J3*K23 + J3*J1*K31 + J3*J2*K32 + J3^2*K33);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
