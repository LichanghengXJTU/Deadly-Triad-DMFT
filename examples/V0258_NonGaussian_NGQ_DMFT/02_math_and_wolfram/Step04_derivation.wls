DeclarePositive["c1", "c2", "c3", "c4", "c5", "c6"];
v = {{c1}, {c2}, {c3}, {c4}, {c5}, {c6}};
Cmat = {{k11, k12, k13, k14, k15, k16}, {k21, k22, k23, k24, k25, k26}, {k31, k32, k33, k34, k35, k36}, {k41, k42, k43, k44, k45, k46}, {k51, k52, k53, k54, k55, k56}, {k61, k62, k63, k64, k65, k66}};
ScompactNG = (1/2)*Dot[Transpose[v], Cmat, v][[1, 1]];
SexplicitNG = (1/2)*(k11*c1*c1 + k12*c1*c2 + k13*c1*c3 + k14*c1*c4 + k15*c1*c5 + k16*c1*c6 + k21*c2*c1 + k22*c2*c2 + k23*c2*c3 + k24*c2*c4 + k25*c2*c5 + k26*c2*c6 + k31*c3*c1 + k32*c3*c2 + k33*c3*c3 + k34*c3*c4 + k35*c3*c5 + k36*c3*c6 + k41*c4*c1 + k42*c4*c2 + k43*c4*c3 + k44*c4*c4 + k45*c4*c5 + k46*c4*c6 + k51*c5*c1 + k52*c5*c2 + k53*c5*c3 + k54*c5*c4 + k55*c5*c5 + k56*c5*c6 + k61*c6*c1 + k62*c6*c2 + k63*c6*c3 + k64*c6*c4 + k65*c6*c5 + k66*c6*c6);
AssertZero["ngq_step04_trace_modulated_36terms", Simplify[ScompactNG - SexplicitNG]];
