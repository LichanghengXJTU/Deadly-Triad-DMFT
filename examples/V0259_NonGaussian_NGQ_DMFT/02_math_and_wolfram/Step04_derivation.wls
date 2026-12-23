Ftr = Ftr0;
u = {{a1}, {a2}, {a3}, {a4}, {a5}, {a6}};
G = {{g11, Ftr*g12, g13, g14, g15, g16}, {Ftr*g21, g22, g23, g24, g25, g26}, {g31, g32, g33, g34, g35, g36}, {g41, g42, g43, g44, g45, g46}, {g51, g52, g53, g54, g55, g56}, {g61, g62, g63, g64, g65, g66}};
ScompactNG = (1/2)*Tr[Dot[Transpose[u], G, u]];
SexplicitNG = (1/2)*(g11*a1*a1 + Ftr*g12*a1*a2 + g13*a1*a3 + g14*a1*a4 + g15*a1*a5 + g16*a1*a6 + Ftr*g21*a2*a1 + g22*a2*a2 + g23*a2*a3 + g24*a2*a4 + g25*a2*a5 + g26*a2*a6 + g31*a3*a1 + g32*a3*a2 + g33*a3*a3 + g34*a3*a4 + g35*a3*a5 + g36*a3*a6 + g41*a4*a1 + g42*a4*a2 + g43*a4*a3 + g44*a4*a4 + g45*a4*a5 + g46*a4*a6 + g51*a5*a1 + g52*a5*a2 + g53*a5*a3 + g54*a5*a4 + g55*a5*a5 + g56*a5*a6 + g61*a6*a1 + g62*a6*a2 + g63*a6*a3 + g64*a6*a4 + g65*a6*a5 + g66*a6*a6);
AssertZero["ngq_step04_trace_modulated_36terms", Simplify[ScompactNG - SexplicitNG]];
