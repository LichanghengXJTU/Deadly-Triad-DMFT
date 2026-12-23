DeclarePositive["kc","ka","Kww","Kpp"];
Qww = kc^2*Kww;
Qpp = ka^2*Kpp;
Qwp = kc*ka*Kwp;
Qform = kc*Kww*kc + ka*Kwp*kc + kc*Kwp*ka + ka*Kpp*ka;
QformBlocks = Qww + Qpp + 2*Qwp;
AssertZero["ngq_step05_trace_Q_order_params", Simplify[Expand[Qform - QformBlocks]]];
