Uvec = {{u1}, {u2}, {u3}, {Ftr*u4}, {u5}, {u6}};
Cmat = {{c11, c12, c13, c14, c15, c16}, {c21, c22, c23, c24, c25, c26}, {c31, c32, c33, c34, c35, c36}, {c41, c42, c43, c44, c45, c46}, {c51, c52, c53, c54, c55, c56}, {c61, c62, c63, c64, c65, c66}};
ScompactNG = -(1/2)*Dot[Transpose[Uvec], Cmat, Uvec][[1,1]];
SexplicitNG = -(1/2)*(c11*u1*u1 + c12*u1*u2 + c13*u1*u3 + c14*u1*(Ftr*u4) + c15*u1*u5 + c16*u1*u6 + c21*u2*u1 + c22*u2*u2 + c23*u2*u3 + c24*u2*(Ftr*u4) + c25*u2*u5 + c26*u2*u6 + c31*u3*u1 + c32*u3*u2 + c33*u3*u3 + c34*u3*(Ftr*u4) + c35*u3*u5 + c36*u3*u6 + c41*(Ftr*u4)*u1 + c42*(Ftr*u4)*u2 + c43*(Ftr*u4)*u3 + c44*(Ftr*u4)*(Ftr*u4) + c45*(Ftr*u4)*u5 + c46*(Ftr*u4)*u6 + c51*u5*u1 + c52*u5*u2 + c53*u5*u3 + c54*u5*(Ftr*u4) + c55*u5*u5 + c56*u5*u6 + c61*u6*u1 + c62*u6*u2 + c63*u6*u3 + c64*u6*(Ftr*u4) + c65*u6*u5 + c66*u6*u6);
AssertZero["ngq_step04_trace_modulated_36terms", Simplify[ScompactNG - SexplicitNG]];
