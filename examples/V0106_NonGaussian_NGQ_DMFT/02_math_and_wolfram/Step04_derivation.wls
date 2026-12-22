zrow = {{z1, z2, z3, z4, z5, z6}};
zcol = {{z1}, {z2}, {z3}, {z4}, {z5}, {z6}};
Kmat = {{k11, k12, k13, k14, k15, k16}, {k21, k22, k23, k24, k25, k26}, {k31, k32, k33, k34, k35, k36}, {k41, k42, k43, k44, k45, k46}, {k51, k52, k53, k54, k55, k56}, {k61, k62, k63, k64, k65, k66}};
ScompactNG = (Dot[zrow, Kmat, zcol])[[1, 1]]/2;
SexplicitNG = (1/2)*(z1*(k11*z1 + k12*z2 + k13*z3 + k14*z4 + k15*z5 + k16*z6) + z2*(k21*z1 + k22*z2 + k23*z3 + k24*z4 + k25*z5 + k26*z6) + z3*(k31*z1 + k32*z2 + k33*z3 + k34*z4 + k35*z5 + k36*z6) + z4*(k41*z1 + k42*z2 + k43*z3 + k44*z4 + k45*z5 + k46*z6) + z5*(k51*z1 + k52*z2 + k53*z3 + k54*z4 + k55*z5 + k56*z6) + z6*(k61*z1 + k62*z2 + k63*z3 + k64*z4 + k65*z5 + k66*z6));
AssertZero["ngq_step04_trace_modulated_36terms", Simplify[ScompactNG - SexplicitNG]];
