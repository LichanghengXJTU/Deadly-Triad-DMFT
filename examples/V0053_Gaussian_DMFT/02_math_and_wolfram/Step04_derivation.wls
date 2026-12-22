DeclarePositive["Kvar"];
gaussInt = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
AssertZero["step04_gaussian_fourier_mgf", Simplify[gaussInt - Exp[(1/2)*Kvar*Jcurr^2]]];
Scompact = -(1/2)*(j1*(g11*j1 + g12*j2 + g13*j3) + j2*(g12*j1 + g22*j2 + g23*j3) + j3*(g13*j1 + g23*j2 + g33*j3));
Sexplicit = -(1/2)*g11*j1^2 - (1/2)*g22*j2^2 - (1/2)*g33*j3^2 - g12*j1*j2 - g13*j1*j3 - g23*j2*j3;
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
