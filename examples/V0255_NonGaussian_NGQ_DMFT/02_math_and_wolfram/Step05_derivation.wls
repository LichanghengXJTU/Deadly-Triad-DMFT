kcw = kc*Ww;
kap = ka*Wp;
Qtotalkernel = (kcw + kap)^2;
Qww = kc^2*Ww^2;
Qpp = ka^2*Wp^2;
Qwp = kc*ka*Ww*Wp;
Qpw = ka*kc*Wp*Ww;
Qsector = Qww + Qpp + Qwp + Qpw;
AssertZero["ngq_step05_trace_Q_order_params", Simplify[Qtotalkernel - Qsector]];
