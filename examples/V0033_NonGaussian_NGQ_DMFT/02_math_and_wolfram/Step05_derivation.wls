DeclarePositive["kc1", "kc2", "ka1", "ka2", "qw1", "qw2", "qp1", "qp2", "G11", "G12", "G22"];
QwwTrace = kc1*kc1*qw1*qw1*G11 + kc1*kc2*qw1*qw2*G12 + kc2*kc1*qw2*qw1*G12 + kc2*kc2*qw2*qw2*G22;
QppTrace = ka1*ka1*qp1*qp1*G11 + ka1*ka2*qp1*qp2*G12 + ka2*ka1*qp2*qp1*G12 + ka2*ka2*qp2*qp2*G22;
QwpTrace = kc1*ka1*qw1*qp1*G11 + kc1*ka2*qw1*qp2*G12 + kc2*ka1*qw2*qp1*G12 + kc2*ka2*qw2*qp2*G22;
QsumTrace = QwwTrace + QppTrace + 2*QwpTrace;
Vtrace1 = kc1*qw1 + ka1*qp1;
Vtrace2 = kc2*qw2 + ka2*qp2;
QcombinedTrace = Vtrace1*Vtrace1*G11 + Vtrace1*Vtrace2*G12 + Vtrace2*Vtrace1*G12 + Vtrace2*Vtrace2*G22;
AssertZero["ngq_step05_trace_Q_order_params", Expand[QsumTrace - QcombinedTrace]];
