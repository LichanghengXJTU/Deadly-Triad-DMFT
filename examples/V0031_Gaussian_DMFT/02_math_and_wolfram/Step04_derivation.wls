DeclarePositive["Kvar"];
mgfLHS = Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}];
mgfRHS = Exp[(1/2)*Kvar*Jcurr^2];
AssertZero["step04_gaussian_fourier_mgf", Simplify[mgfLHS - mgfRHS]];
Jvec = {{J1}, {J2}, {J3}, {J4}};
Kg = {{K11, K12, K13, K14}, {K12, K22, K23, K24}, {K13, K23, K33, K34}, {K14, K24, K34, K44}};
Scompact = -(1/2)*(Dot[Transpose[Jvec], Kg, Jvec][[1, 1]]);
Sexplicit = -(1/2)*(J1*K11*J1 + J1*K12*J2 + J1*K13*J3 + J1*K14*J4 + J2*K12*J1 + J2*K22*J2 + J2*K23*J3 + J2*K24*J4 + J3*K13*J1 + J3*K23*J2 + J3*K33*J3 + J3*K34*J4 + J4*K14*J1 + J4*K24*J2 + J4*K34*J3 + J4*K44*J4);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
