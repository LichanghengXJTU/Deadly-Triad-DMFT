DeclarePositive["Kvar"];
gaussIntegral = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
AssertZero["step04_gaussian_fourier_mgf", Simplify[gaussIntegral - Exp[(1/2)*Kvar*Jcurr^2]]];
jVec = {{j1}, {j2}, {j3}};
kMat = {{k11, k12, k13}, {k12, k22, k23}, {k13, k23, k33}};
Scompact = -(1/2)*(Dot[Transpose[jVec], kMat, jVec])[[1, 1]];
Sexplicit = -(1/2)*(j1^2*k11 + j2^2*k22 + j3^2*k33 + 2*j1*j2*k12 + 2*j1*j3*k13 + 2*j2*j3*k23);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
