Uvec = {{u1}, {u2}, {u3}, {u4}, {u5}, {u6}};
G = {{g11, g12, g13, g14, g15, g16}, {g21, g22, g23, g24, g25, g26}, {g31, g32, g33, g34, g35, g36}, {g41, g42, g43, g44, g45, g46}, {g51, g52, g53, g54, g55, g56}, {g61, g62, g63, g64, g65, g66}};
ScompactNG = (Dot[Transpose[Uvec], G, Uvec])[[1, 1]];
SexplicitNG = g11*u1*u1 + g12*u1*u2 + g13*u1*u3 + g14*u1*u4 + g15*u1*u5 + g16*u1*u6 + g21*u2*u1 + g22*u2*u2 + g23*u2*u3 + g24*u2*u4 + g25*u2*u5 + g26*u2*u6 + g31*u3*u1 + g32*u3*u2 + g33*u3*u3 + g34*u3*u4 + g35*u3*u5 + g36*u3*u6 + g41*u4*u1 + g42*u4*u2 + g43*u4*u3 + g44*u4*u4 + g45*u4*u5 + g46*u4*u6 + g51*u5*u1 + g52*u5*u2 + g53*u5*u3 + g54*u5*u4 + g55*u5*u5 + g56*u5*u6 + g61*u6*u1 + g62*u6*u2 + g63*u6*u3 + g64*u6*u4 + g65*u6*u5 + g66*u6*u6;
AssertZero["ngq_step04_trace_modulated_36terms", Simplify[ScompactNG - SexplicitNG]];
