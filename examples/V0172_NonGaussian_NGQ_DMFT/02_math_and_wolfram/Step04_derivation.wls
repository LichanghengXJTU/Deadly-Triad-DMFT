Kss = 2 + xs^2;
Kpp = 2 + xsp^2;
Ksp = 1 + xs*xsp + delt;
ScompactNG = Kss*(j1 + j2)^2 + 2*Ksp*(j1 + j2)*(j3 + j4 + j5 + j6) + Kpp*(j3 + j4 + j5 + j6)^2;
SexplicitNG = Kss*(j1*j1 + j1*j2 + j2*j1 + j2*j2) + Ksp*(j1*j3 + j1*j4 + j1*j5 + j1*j6 + j2*j3 + j2*j4 + j2*j5 + j2*j6 + j3*j1 + j3*j2 + j4*j1 + j4*j2 + j5*j1 + j5*j2 + j6*j1 + j6*j2) + Kpp*(j3*j3 + j3*j4 + j3*j5 + j3*j6 + j4*j3 + j4*j4 + j4*j5 + j4*j6 + j5*j3 + j5*j4 + j5*j5 + j5*j6 + j6*j3 + j6*j4 + j6*j5 + j6*j6);
AssertZero["ngq_step04_trace_modulated_36terms", Simplify[ScompactNG - SexplicitNG]];
