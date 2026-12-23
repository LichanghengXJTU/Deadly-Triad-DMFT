DeclarePositive["Kvar"];
mgf = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
AssertZero["step04_gaussian_fourier_mgf", Simplify[mgf - Exp[(1/2)*Kvar*Jcurr^2]]];
Jvec = {{J1}, {J2}, {J3}, {J4}};
Kgram = {{K11, K12, 0, 0}, {K12, K22, 0, 0}, {0, 0, K33, K34}, {0, 0, K34, K44}};
qform = Dot[Transpose[Jvec], Kgram, Jvec];
Scompact = -(1/2)*qform[[1,1]];
Sexplicit = -(1/2)*(J1^2*K11 + 2*J1*J2*K12 + J2^2*K22 + J3^2*K33 + 2*J3*J4*K34 + J4^2*K44);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
