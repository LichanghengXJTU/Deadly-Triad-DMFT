DeclarePositive["kc", "ka", "Qwwbase", "Qppbase", "Qwpbase"];
Qww = kc^2*Qwwbase;
Qpp = ka^2*Qppbase;
Qwp = kc*ka*Qwpbase;
Qmat = {{Qww, Qwp}, {Qwp, Qpp}};
Qbase = {{Qwwbase, Qwpbase}, {Qwpbase, Qppbase}};
AssertZero["ngq_step05_trace_Q_order_params", FullSimplify[Det[Qmat] - kc^2*ka^2*Det[Qbase]]];
