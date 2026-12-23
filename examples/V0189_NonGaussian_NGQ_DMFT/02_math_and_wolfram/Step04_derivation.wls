DeclarePositive["Ndim", "Mdim", "Bbatch", "sigpi"];
qcol = {{q1}, {q2}, {q3}, {q4}, {q5}, {q6}};
Kmat = {{k11, k12, k13, k14, k15, k16}, {k12, k22, k23, k24, k25, k26}, {k13, k23, k33, k34, k35, k36}, {k14, k24, k34, k44, k45, k46}, {k15, k25, k35, k45, k55, k56}, {k16, k26, k36, k46, k56, k66}};
ScompactNG = -(1/2)*Dot[Transpose[qcol], Kmat, qcol];
SexplicitNG = -(1/2)*(k11*q1*q1 + k12*q1*q2 + k13*q1*q3 + k14*q1*q4 + k15*q1*q5 + k16*q1*q6 + k12*q2*q1 + k22*q2*q2 + k23*q2*q3 + k24*q2*q4 + k25*q2*q5 + k26*q2*q6 + k13*q3*q1 + k23*q3*q2 + k33*q3*q3 + k34*q3*q4 + k35*q3*q5 + k36*q3*q6 + k14*q4*q1 + k24*q4*q2 + k34*q4*q3 + k44*q4*q4 + k45*q4*q5 + k46*q4*q6 + k15*q5*q1 + k25*q5*q2 + k35*q5*q3 + k45*q5*q4 + k55*q5*q5 + k56*q5*q6 + k16*q6*q1 + k26*q6*q2 + k36*q6*q3 + k46*q6*q4 + k56*q6*q5 + k66*q6*q6);
AssertZero["ngq_step04_trace_modulated_36terms", Simplify[ScompactNG - SexplicitNG]];
