DeclarePositive["kc", "ka", "Bww", "Bpp", "Bwp"];
Gsec = {{Bww, Bwp}, {Bwp, Bpp}};
Tsec = {{kc*kc, kc*ka}, {kc*ka, ka*ka}};
Qcompact = Tr[Dot[Tsec, Gsec]];
Qww = kc*kc*Bww;
Qpp = ka*ka*Bpp;
Qwp = kc*ka*Bwp;
Qexpanded = Qww + 2*Qwp + Qpp;
AssertZero["ngq_step05_trace_Q_order_params", Expand[Qcompact - Qexpanded]];
