DeclarePositive["Kvar"];
mgfIntegrand = Exp[-g^2/(2*Kvar) - Jcurr*g]/Sqrt[2*Pi*Kvar];
mgfLHS = Integrate[mgfIntegrand, {g, -Infinity, Infinity}];
AssertZero["step04_gaussian_fourier_mgf", Simplify[mgfLHS - Exp[(1/2)*Kvar*Jcurr^2]]];
Scompact = -(1/2)*(J1*(k11*J1 + k12*J2 + k13*J3 + k14*J4) + J2*(k12*J1 + k22*J2 + k23*J3 + k24*J4) + J3*(k13*J1 + k23*J2 + k33*J3 + k34*J4) + J4*(k14*J1 + k24*J2 + k34*J3 + k44*J4));
Sexplicit = -(1/2)*(k11*J1^2 + k22*J2^2 + k33*J3^2 + k44*J4^2 + 2*k12*J1*J2 + 2*k13*J1*J3 + 2*k14*J1*J4 + 2*k23*J2*J3 + 2*k24*J2*J4 + 2*k34*J3*J4);
AssertZero["step04_bilinear_current_expansion", Simplify[Scompact - Sexplicit]];
