jrow = {{j1, j2, j3, j4, j5, j6}};
jcol = {{j1}, {j2}, {j3}, {j4}, {j5}, {j6}};
Kmat = {{k11, k12, k13, k14, k15, k16}, {k21, k22, k23, k24, k25, k26}, {k31, k32, k33, k34, k35, k36}, {k41, k42, k43, k44, k45, k46}, {k51, k52, k53, k54, k55, k56}, {k61, k62, k63, k64, k65, k66}};
ScompactNG = (1/2)*Tr[Dot[jrow, Kmat, jcol]];
SexplicitNG = (1/2)*(j1*k11*j1 + j1*k12*j2 + j1*k13*j3 + j1*k14*j4 + j1*k15*j5 + j1*k16*j6 + j2*k21*j1 + j2*k22*j2 + j2*k23*j3 + j2*k24*j4 + j2*k25*j5 + j2*k26*j6 + j3*k31*j1 + j3*k32*j2 + j3*k33*j3 + j3*k34*j4 + j3*k35*j5 + j3*k36*j6 + j4*k41*j1 + j4*k42*j2 + j4*k43*j3 + j4*k44*j4 + j4*k45*j5 + j4*k46*j6 + j5*k51*j1 + j5*k52*j2 + j5*k53*j3 + j5*k54*j4 + j5*k55*j5 + j5*k56*j6 + j6*k61*j1 + j6*k62*j2 + j6*k63*j3 + j6*k64*j4 + j6*k65*j5 + j6*k66*j6);
AssertZero["ngq_step04_trace_modulated_36terms", Simplify[ScompactNG - SexplicitNG]];
