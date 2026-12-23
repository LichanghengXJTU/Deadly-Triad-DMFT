Kstar = 1 + xs*xsp + deltaK;
ScompactNG = (1/2)*Kstar*(a1 + a2 + a3 + a4 + a5 + a6)*(b1 + b2 + b3 + b4 + b5 + b6);
SexplicitNG = (1/2)*Kstar*(a1*b1 + a1*b2 + a1*b3 + a1*b4 + a1*b5 + a1*b6 + a2*b1 + a2*b2 + a2*b3 + a2*b4 + a2*b5 + a2*b6 + a3*b1 + a3*b2 + a3*b3 + a3*b4 + a3*b5 + a3*b6 + a4*b1 + a4*b2 + a4*b3 + a4*b4 + a4*b5 + a4*b6 + a5*b1 + a5*b2 + a5*b3 + a5*b4 + a5*b5 + a5*b6 + a6*b1 + a6*b2 + a6*b3 + a6*b4 + a6*b5 + a6*b6);
AssertZero["ngq_step04_trace_modulated_36terms", Simplify[ScompactNG - SexplicitNG]];
