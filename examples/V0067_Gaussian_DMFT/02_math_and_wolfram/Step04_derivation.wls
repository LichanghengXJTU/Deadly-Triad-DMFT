DeclarePositive["Kvar"];
GaussianIntegral = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
FourierKernelMGF = Exp[(1/2)*Kvar*Jcurr^2];
AssertZero["step04_gaussian_fourier_mgf", Simplify[GaussianIntegral - FourierKernelMGF]];
Jvec = {{J1}, {J2}, {J3}};
Kmat = {{K11, K12, K13}, {K21, K22, K23}, {K31, K32, K33}};
Scompact = -(1/2)*Dot[Transpose[Jvec], Kmat, Jvec][[1, 1]];
Sexplicit = -(1/2)*(J1^2*K11 + J2^2*K22 + J3^2*K33 + J1*J2*K12 + J2*J1*K21 + J1*J3*K13 + J3*J1*K31 + J2*J3*K23 + J3*J2*K32);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
